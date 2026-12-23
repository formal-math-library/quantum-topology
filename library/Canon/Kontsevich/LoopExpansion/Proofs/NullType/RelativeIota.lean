import Canon.Aarhus.Proofs.JacobiIota
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.Placing
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeJoining
import Canon.Lemmas.LMO.CombWord

/-!
# The maps `ι_n` with one component kept

Le, Murakami and Ohtsuki replace every solid component by the forests `T_m^n`. Here one site keeps
its legs in their order and every other site is replaced. A component of the graph that is left
without legs at the kept site gives zero.

The map respects STU at a replaced site by Proposition 2.8 of their paper, and at the kept site
because merging two kept legs commutes with the gluing.

## Main definitions

* `SkeinStructure.NullType.glueKeep`: gluing some of the legs of a graph and placing the others.
* `SkeinStructure.NullType.relativeIota`: the linear map.

## Main results

* `SkeinStructure.NullType.relativeValue_eq_glueKeep`: any numbering of the legs that agrees with
  the diagram site by site gives the value.
* `SkeinStructure.NullType.relativeIota_classOn`: the same for classes placed on the sites.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace SkeinStructure.NullType

variable {R : Type} [CommRing R]

/-- Some vertices of the graph have all their edges among themselves. -/
def HasClosedPart {V L : Type} (G : LeggedGraph V L) : Prop :=
  ∃ C : V → Prop, (∃ v, C v) ∧
    ∀ v, C v → ∀ i : Fin 3, ∃ w j, C w ∧ G.mate (.inl (v, i)) = .inl (w, j)

/-- A graph with a vertex linked to no leg has a closed part. -/
theorem hasClosedPart_of_not_linked {V L : Type} (G : Diagram V L)
    (h : ¬∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) : HasClosedPart G.toLegged := by
  simp only [not_forall, not_exists] at h
  obtain ⟨v, hv⟩ := h
  refine ⟨fun u => G.Linked (.inl v) (.inl u), ⟨v, Diagram.Linked.refl _ _⟩, fun u hu i => ?_⟩
  have h' := hu.trans (G.linked_pair (Sum.inl (u, i)))
  rcases hw : G.pair (Sum.inl (u, i)) with ⟨w, j⟩ | l
  · rw [hw] at h'
    exact ⟨w, j, h', hw⟩
  · rw [hw] at h'
    exact absurd h' (hv l)

/-- A graph with a closed part has a vertex linked to no leg. -/
theorem not_linked_of_hasClosedPart {V L : Type} (G : Diagram V L)
    (h : HasClosedPart G.toLegged) : ¬∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) := by
  obtain ⟨C, ⟨v, hv⟩, hC⟩ := h
  intro hlk
  obtain ⟨l, hl⟩ := hlk v
  suffices key : ∀ a, G.Linked (Sum.inl v) a → ∃ w, C w ∧ a = Sum.inl w by
    obtain ⟨w, -, hw⟩ := key _ hl
    cases hw
  intro a ha
  induction ha with
  | refl => exact ⟨v, hv, rfl⟩
  | tail _ hadj ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨z, hz, hz'⟩ := hadj
    rcases z with ⟨u, i⟩ | m
    · obtain rfl : u = w := Sum.inl_injective hz
      obtain ⟨w', j, hw', e⟩ := hC u hw i
      rw [← hz', show G.pair (Sum.inl (u, i)) = Sum.inl (w', j) from e]
      exact ⟨w', hw', rfl⟩
    · cases hz

namespace Placing

variable {S L : Type} [Fintype L] [DecidableEq L] {κ : S → SiteKind}

/-- A graph with a closed part is placed as zero. -/
theorem classOn_legged_symm_eq_zero (p : Placing S L) {V : Type} [Fintype V]
    {G : LeggedGraph V L} (h : HasClosedPart G) :
    p.classOn R κ ((Space.legged R L).symm (LeggedGraph.cls R G)) = 0 := by
  classical
  rw [Space.legged_symm_cls, classOn_cls, dif_neg]
  exact not_linked_of_hasClosedPart (Diagram.ofLegged G) (by rwa [Diagram.toLegged_ofLegged])

/-- Placings that list the legs alike at every site give the same classes. -/
theorem classOn_congr {p q : Placing S L} (h : ∀ s, (κ s).SameLegs (p.legs s) (q.legs s)) :
    p.classOn R κ = q.classOn R κ := by
  classical
  refine Space.hom_ext fun n G => ?_
  rw [← Diagram.cls_fin, classOn_cls, classOn_cls]
  split_ifs with hG
  · refine TangleSpace.of_iso (D := q.diagram G hG) (E := p.diagram G hG)
      ⟨Equiv.refl _, Equiv.refl L, ?_, fun s => ?_⟩
    · refine ((congrArg G.map (Equiv.ext ?_)).trans G.map_refl).symm
      rintro (⟨v, i⟩ | l) <;> rfl
    · change (κ s).SameLegs (p.legs s) ((q.legs s).map id)
      rw [List.map_id]
      exact h s
  · rfl

/-- STU for placed classes. -/
theorem classOn_sub_classOn_swap_eq (p : Placing S L) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {l₁ l₂ : List L} {a b : L}
    (hab : a ≠ b) (hl : p.legs s = l₁ ++ a :: b :: l₂) (π : {l : L // l ≠ a} ≃ {l : L // l ≠ b})
    (hπ : ∀ l, (π l : L) = Equiv.swap a b l) (z : Space R L) :
    p.classOn R κ z - (p.map (Equiv.swap a b)).classOn R κ z =
      (p.fuse b).classOn R κ ((Space.legged R _).symm
        (mapLegsCls R π (fuseLegsCls R hab (Space.legged R L z)))) := by
  classical
  refine LinearMap.congr_fun (f := p.classOn R κ - (p.map (Equiv.swap a b)).classOn R κ)
    (g := (p.fuse b).classOn R κ ∘ₗ (Space.legged R _).symm.toLinearMap ∘ₗ mapLegsCls R π ∘ₗ
      fuseLegsCls R hab ∘ₗ (Space.legged R L).toLinearMap) (Space.hom_ext fun n G => ?_) z
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin]
  by_cases hG : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)
  · rw [p.classOn_sub_classOn_swap R κ G hG hs hab hl]
    refine congrArg _ ?_
    refine ((LinearEquiv.symm_apply_apply _ _).symm.trans (congrArg (Space.legged R _).symm ?_))
    -- the graph does not depend on the lists, so one list of all legs will do
    let q : Placing (Fin 1) L :=
      { legs := fun _ => Finset.univ.toList
        legs_nodup := fun _ => Finset.nodup_toList _
        legs_disjoint := fun _ _ h => absurd (Subsingleton.elim _ _) h
        legs_cover := fun l => ⟨0, Finset.mem_toList.2 (Finset.mem_univ l)⟩ }
    exact _root_.LMO.legged_fuse (q.diagram G hG) hab π hπ
  · rw [classOn_cls, classOn_cls, dif_neg hG, dif_neg hG, sub_zero, Space.legged_cls,
      fuseLegsCls_cls, mapLegsCls_cls, classOn_legged_symm_eq_zero]
    obtain ⟨C, ⟨v, hv⟩, hC⟩ := hasClosedPart_of_not_linked G hG
    refine ⟨fun u => ∃ w, C w ∧ u = Sum.inl w, ⟨_, v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ i
    obtain ⟨w, j, hw, e⟩ := hC u hu i
    refine ⟨_, j, ⟨w, hw, rfl⟩, ?_⟩
    rw [mapLegs, fuseLegs, map_map]
    refine (map_mate _ _ (keptPort (.inl (u, i)))).trans ?_
    rw [addEdge_mate_kept, e]
    rfl

end Placing

section Keep

variable {A A' B B' : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] [DecidableEq B]
  [DecidableEq B']

omit [DecidableEq B] [DecidableEq B'] in
/-- Renaming the glued legs and the kept legs commutes with pairing. -/
theorem partialPairCls_mapLegsCls (c : R) (α : A ≃ A') (β : B ≃ B') (v : LeggedSpace R A)
    (u : LeggedSpace R (A ⊕ B)) :
    partialPairCls c (mapLegsCls R α v) (mapLegsCls R (α.sumCongr β) u) =
      mapLegsCls R β (partialPairCls c v u) := by
  simp only [partialPairCls, LinearMap.compr₂_apply]
  rw [unionCls_mapLegsCls, mapLegsCls_trans,
    show (α.sumCongr (α.sumCongr β)).trans (Equiv.sumAssoc A' A' B').symm =
      (Equiv.sumAssoc A A B).symm.trans ((α.sumCongr α).sumCongr β) from
        Equiv.ext (by rintro (x | x | x) <;> rfl), ← mapLegsCls_trans,
    joinLegsCls_mapLegsCls c sumComm_involutive sumComm_ne sumComm_involutive sumComm_ne _ _
      (by rintro (x | x) <;> rfl)]

variable (κ' : Unit → SiteKind) (δ : R)

/-- The legs `A` of a graph glued to `v`, the others placed at the kept site. -/
def glueKeep (v : LeggedSpace R A) (p : Placing Unit B) :
    LeggedSpace R (A ⊕ B) →ₗ[R] TangleSpace R κ' :=
  p.classOn R κ' ∘ₗ (Space.legged R B).symm.toLinearMap ∘ₗ partialPairCls δ v

/-- Renaming all legs changes nothing. -/
theorem glueKeep_mapLegsCls (α : A ≃ A') (β : B ≃ B') (v : LeggedSpace R A) (p : Placing Unit B)
    (u : LeggedSpace R (A ⊕ B)) :
    glueKeep κ' δ (mapLegsCls R α v) (p.map β) (mapLegsCls R (α.sumCongr β) u) =
      glueKeep κ' δ v p u := by
  simp only [glueKeep, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [partialPairCls_mapLegsCls, ← p.classOn_map_relabelLegs R κ' β]
  congr 1
  apply (Space.legged R B').injective
  rw [Space.legged_relabelLegs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- A graph with a closed part glues to zero. -/
theorem glueKeep_cls_eq_zero (v : LeggedSpace R A) (p : Placing Unit B) {V : Type} [Fintype V]
    (G : LeggedGraph V (A ⊕ B)) (h : HasClosedPart G) :
    glueKeep κ' δ v p (LeggedGraph.cls R G) = 0 := by
  refine LinearMap.congr_fun (g := 0) (f := p.classOn R κ' ∘ₗ (Space.legged R B).symm.toLinearMap ∘ₗ
    (partialPairCls δ).flip (LeggedGraph.cls R G)) (LeggedGraph.hom_ext fun k P => ?_) v
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, partialPairCls, LinearMap.compr₂_apply,
    unionCls_cls, mapLegsCls_cls, joinLegsCls_cls, joinValue, map_smul, LinearMap.zero_apply,
    LinearEquiv.coe_coe]
  rw [Placing.classOn_legged_symm_eq_zero, smul_zero]
  obtain ⟨C, ⟨u, hu⟩, hC⟩ := h
  refine ⟨fun y => ∃ z, C z ∧ y = Sum.inr z, ⟨_, u, hu, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ i
  obtain ⟨w, j, hw, e⟩ := hC z hz i
  refine ⟨_, j, ⟨w, hw, rfl⟩, joinLegs_mate_of_mate _ _ _ _ ?_⟩
  refine (map_mate _ _ _).trans ((congrArg _ (union_mate_inr P G (.inl (z, i)))).trans ?_)
  rw [e]
  rfl

omit [DecidableEq B] [DecidableEq B'] in
/-- A relabelling of the legs commutes with merging two of them. -/
theorem fuseLegsCls_relabel {L L' : Type} [Fintype L] [Fintype L'] [DecidableEq L]
    [DecidableEq L'] (e : L ≃ L') {a c : L} (h : a ≠ c) {a' c' : L'} (ha : e a = a')
    (hc : e c = c') (h' : a' ≠ c') (u : LeggedSpace R L) :
    fuseLegsCls R h' (mapLegsCls R e u) =
      mapLegsCls R (e.subtypeEquiv (p := fun l => l ≠ a) (q := fun l => l ≠ a') fun _ => by
        rw [← ha]; exact e.injective.ne_iff.symm) (fuseLegsCls R h u) := by
  subst ha hc
  exact fuseLegsCls_mapLegsCls e h u

end Keep

variable [Algebra ℚ R] {m : ℕ} {κ : Fin (m + 1) → SiteKind} (x : Fin (m + 1))

section Value

variable (D : TangleDiagram (Fin (m + 1)))

/-- The places at the removed sites, as names of the legs that are not kept. -/
def removedPlaces :
    (Σ i, Fin (D.numLegs (x.succAbove i))) ≃ {l : D.L // l ∉ D.legs x} :=
  Equiv.ofBijective (fun z => ⟨D.legPlaces ⟨x.succAbove z.1, z.2⟩, fun h =>
      D.legs_disjoint _ x (Fin.succAbove_ne x z.1) (List.get_mem _ _) h⟩)
    ⟨by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      have h' := D.legPlaces.injective (congrArg Subtype.val h)
      simp only [Sigma.mk.injEq] at h'
      obtain rfl := Fin.succAbove_right_injective h'.1
      exact congrArg (Sigma.mk i) (eq_of_heq h'.2), fun ⟨l, hl⟩ => by
      obtain ⟨⟨s, a⟩, rfl⟩ := D.legPlaces.surjective l
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (show s ≠ x by
        rintro rfl; exact hl (List.get_mem _ _))
      exact ⟨⟨i, a⟩, rfl⟩⟩

/-- The legs kept, in their order. -/
abbrev keptPlacing : Placing Unit {l : D.L // l ∈ D.legs x} :=
  (Placing.ofDiagram D).kept x

/-- The legs as those removed and those kept. -/
def splitKept : D.L ≃ {l : D.L // l ∉ D.legs x} ⊕ {l : D.L // l ∈ D.legs x} :=
  (Equiv.sumCompl fun l => l ∈ D.legs x).symm.trans (Equiv.sumComm _ _)

variable (R) in
/-- The forests of the removed sites, their legs carrying the names of the legs at the same
places. -/
def removedForests (n : ℕ) : LeggedSpace R {l : D.L // l ∉ D.legs x} :=
  mapLegsCls R (removedPlaces x D)
    (Canon.FiniteType.LMO.circleForests R n fun i => D.numLegs (x.succAbove i))

variable (R κ) in
/-- The value on a diagram. -/
def relativeValue (δ : R) (n : ℕ) : TangleSpace R (fun _ : Unit => κ x) :=
  glueKeep _ δ (removedForests R x D n) (keptPlacing x D)
    (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R)))

/-- Two numberings that agree circle by circle up to rotation give the same forests. -/
theorem mapLegsCls_circleForests_eq {A : Type} [Fintype A] {k n : ℕ} {a b : Fin k → ℕ}
    (e : (Σ i, Fin (a i)) ≃ A) (f : (Σ i, Fin (b i)) ≃ A)
    (h : ∀ i, (List.ofFn fun l => e ⟨i, l⟩) ~r List.ofFn fun l => f ⟨i, l⟩) :
    mapLegsCls R e (Canon.FiniteType.LMO.circleForests R n a) =
      mapLegsCls R f (Canon.FiniteType.LMO.circleForests R n b) := by
  obtain rfl : a = b := funext fun i => by simpa using (h i).perm.length_eq
  choose r hr using h
  have he : (Equiv.sigmaCongrRight fun i => finRotate (a i) ^ r i).trans e = f := by
    refine Equiv.ext fun ⟨i, l⟩ => ?_
    have hl := congrArg (fun L => L[(l : ℕ)]?) (hr i)
    simp only [List.getElem?_rotate (n := r i)
      (show (l : ℕ) < (List.ofFn fun l => e ⟨i, l⟩).length by simp)] at hl
    rw [List.length_ofFn, List.getElem?_ofFn, List.getElem?_ofFn,
      dif_pos (Nat.mod_lt _ l.pos), dif_pos l.2, Option.some.injEq] at hl
    simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
    exact Eq.trans (congrArg (fun z => e ⟨i, z⟩)
      (Fin.ext (_root_.LMO.placedForests_eq_of.coe_finRotate_pow _ l))) hl
  rw [← he, ← mapLegsCls_trans, Canon.FiniteType.LMO.circleForests, ← familyCls_mapLegsCls]
  simp only [Canon.FiniteType.LMO.forest_rotate_pow]

/-- **Any numbering of the legs that agrees with the diagram site by site gives the value.** -/
theorem relativeValue_eq_glueKeep (δ : R) {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq B] (e : D.L ≃ A ⊕ B) {a : Fin m → ℕ} (w : (Σ i, Fin (a i)) ≃ A)
    (p : Placing Unit B)
    (hw : ∀ i, (List.ofFn fun l => e.symm (.inl (w ⟨i, l⟩))) ~r D.legs (x.succAbove i))
    (hp : (κ x).SameLegs ((p.legs ()).map fun b => e.symm (.inr b)) (D.legs x)) :
    glueKeep (fun _ : Unit => κ x) δ
        (mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n a)) p
        (mapLegsCls R e (Space.legged R D.L (D.graph.cls R))) =
      relativeValue R κ x D δ n := by
  have hB : ∀ b, e.symm (.inr b) ∈ D.legs x := fun b =>
    hp.perm.subset (List.mem_map_of_mem ((p.legs_cover b).elim fun _ h => h))
  have hA : ∀ z, e.symm (.inl z) ∉ D.legs x := fun z => by
    obtain ⟨⟨i, l⟩, rfl⟩ := w.surjective z
    exact fun h => D.legs_disjoint _ x (Fin.succAbove_ne x i)
      ((hw i).perm.subset (List.mem_ofFn.2 ⟨l, rfl⟩)) h
  let α : A ≃ {l : D.L // l ∉ D.legs x} := Equiv.ofBijective (fun z => ⟨_, hA z⟩)
    ⟨fun z z' h => Sum.inl_injective (e.symm.injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      rcases hel : e l with z | b
      · exact ⟨z, Subtype.ext ((congrArg e.symm hel).symm.trans (e.symm_apply_apply l))⟩
      · exact absurd (hB b) (by rwa [← hel, e.symm_apply_apply])⟩
  let β : B ≃ {l : D.L // l ∈ D.legs x} := Equiv.ofBijective (fun b => ⟨_, hB b⟩)
    ⟨fun z z' h => Sum.inr_injective (e.symm.injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      rcases hel : e l with z | b
      · exact absurd hl (by simpa [← hel] using hA z)
      · exact ⟨b, Subtype.ext ((congrArg e.symm hel).symm.trans (e.symm_apply_apply l))⟩⟩
  have he : e.trans (α.sumCongr β) = splitKept x D := by
    refine Equiv.ext fun l => (splitKept x D).symm.injective ?_
    rw [Equiv.symm_apply_apply, Equiv.trans_apply]
    rcases hel : e l with z | b
    · exact (congrArg e.symm hel).symm.trans (e.symm_apply_apply l)
    · exact (congrArg e.symm hel).symm.trans (e.symm_apply_apply l)
  have hF : mapLegsCls R α (mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n a)) =
      removedForests R x D n := by
    rw [mapLegsCls_trans]
    refine mapLegsCls_circleForests_eq _ _ fun i => ?_
    obtain ⟨r, hr⟩ := List.IsRotated.trans (hw i)
      (show D.legs (x.succAbove i) ~r List.ofFn fun l => (D.legs (x.succAbove i)).get l by
        rw [List.ofFn_get])
    refine ⟨r, List.map_injective_iff.2 Subtype.val_injective ?_⟩
    rw [List.map_rotate, List.map_ofFn, List.map_ofFn]
    exact hr
  rw [relativeValue, ← hF, ← glueKeep_mapLegsCls _ δ α β, mapLegsCls_trans e (α.sumCongr β), he]
  simp only [glueKeep, LinearMap.comp_apply]
  refine LinearMap.congr_fun (Placing.classOn_congr fun _ => ?_) _
  have hβ : ((p.map β).legs ()).map Subtype.val = (p.legs ()).map fun b => e.symm (.inr b) := by
    change ((p.legs ()).map β).map Subtype.val = _
    rw [List.map_map]
    rfl
  have hk : ((keptPlacing x D).legs ()).map Subtype.val = D.legs x := List.attach_map_subtype_val _
  exact sameLegs_of_map Subtype.val_injective (hβ.symm ▸ hk.symm ▸ hp)
where
  sameLegs_of_map {α β : Type} {f : α → β} (hf : Function.Injective f) {c : SiteKind}
      {l l' : List α} (h : c.SameLegs (l.map f) (l'.map f)) : c.SameLegs l l' := by
    cases c
    · exact List.map_injective_iff.2 hf h
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, List.map_injective_iff.2 hf ((List.map_rotate f l r).trans hr)⟩
    · exact (List.map_perm_map_iff hf).1 h
    · exact (List.map_perm_map_iff hf).1 h

end Value

section Relations

variable (δ : R) (n : ℕ)

/-- Identified diagrams on intervals and circles have equal values. -/
theorem relativeValue_iso (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {D E : TangleDiagram (Fin (m + 1))} (h : TangleDiagram.Iso κ D E) :
    relativeValue R κ x E δ n = relativeValue R κ x D δ n := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hr : ∀ i, ((D.legs i).map g) ~r E.legs i := fun i => by
    have := hlegs i
    rcases hκ i with h | h <;> rw [h] at this <;> simp only [SiteKind.SameLegs] at this
    · rw [this]
    · exact this.symm
  have hG : E.graph.cls R = Space.relabelLegs R g (D.graph.cls R) := by
    rw [hgraph, Space.relabelLegs_cls, ← Diagram.cls_relabel _ f, Diagram.relabel,
      Diagram.relabelLegs, Diagram.map_map]
    congr 2
    ext (x | x) <;> rfl
  refine (relativeValue_eq_glueKeep x E δ (g.symm.trans (splitKept x D)) (removedPlaces x D)
    (keptPlacing x D) (fun i => ?_) ?_).symm.trans ?_
  rotate_left 2
  · rw [hG, Space.legged_relabelLegs, mapLegsCls_trans, ← Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.refl_trans]
    rfl
  · refine List.IsRotated.trans ?_ (hr (x.succAbove i))
    conv_rhs => rw [← D.ofFn_legPlaces (x.succAbove i)]
    rw [List.map_ofFn]
    rfl
  · refine SiteKind.SameLegs.trans ?_ (hlegs x).symm
    refine SiteKind.SameLegs.of_eq _ ?_
    conv_rhs => rw [← List.attach_map_subtype_val (D.legs x), List.map_map]
    rfl

/-- The value changes sign under AS. -/
theorem relativeValue_swapSlots (D : TangleDiagram (Fin (m + 1))) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    relativeValue R κ x (D.swapSlots v i j) δ n = -relativeValue R κ x D δ n := by
  change glueKeep _ δ (removedForests R x D n) (keptPlacing x D) (mapLegsCls R (splitKept x D)
    (Space.legged R D.L ((D.graph.conj _).cls R))) = _
  rw [Diagram.cls_swap_slots _ _ hij, map_neg, map_neg, map_neg]
  rfl

/-- The value respects IHX. -/
theorem relativeValue_ihx (D : TangleDiagram (Fin (m + 1))) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    relativeValue R κ x D δ n = relativeValue R κ x (D.ihxSwap v w 1 hD (by decide)) δ n +
      relativeValue R κ x (D.ihxSwap v w 2 hD (by decide)) δ n := by
  change _ = glueKeep _ δ (removedForests R x D n) (keptPlacing x D) (mapLegsCls R (splitKept x D)
      (Space.legged R D.L ((D.graph.conj _).cls R))) +
    glueKeep _ δ (removedForests R x D n) (keptPlacing x D) (mapLegsCls R (splitKept x D)
      (Space.legged R D.L ((D.graph.conj _).cls R)))
  rw [relativeValue, Diagram.cls_ihx _ hvw hD, map_add, map_add, map_add]

/-- The value respects STU at a replaced site, by Proposition 2.8 of Le, Murakami and
Ohtsuki. -/
theorem relativeValue_stu_of_ne (D : TangleDiagram (Fin (m + 1))) (i₀ : Fin m)
    (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hl : D.legs (x.succAbove i₀) = l₁ ++ p :: q :: l₂) :
    relativeValue R κ x (D.fuse p q hpq) δ n =
      relativeValue R κ x D δ n -
        relativeValue R κ x (D.permLegs (Equiv.swap p q)) δ n := by
  classical
  have hpm : p ∈ D.legs (x.succAbove i₀) := by simp [hl]
  have hqm : q ∈ D.legs (x.succAbove i₀) := by simp [hl]
  have hoff : ∀ t, t ≠ x.succAbove i₀ → p ∉ D.legs t ∧ q ∉ D.legs t := fun t ht =>
    ⟨fun h => D.legs_disjoint t _ ht h hpm, fun h => D.legs_disjoint t _ ht h hqm⟩
  have hx := hoff x (Fin.succAbove_ne x i₀).symm
  set a : {l : D.L // l ∉ D.legs x} := ⟨p, hx.1⟩
  set b : {l : D.L // l ∉ D.legs x} := ⟨q, hx.2⟩
  have hab : a ≠ b := fun h => hpq (congrArg Subtype.val h)
  set P := l₁.length with hPdef
  set M : Fin m → ℕ := fun i => D.numLegs (x.succAbove i)
  have hms : M i₀ = P + l₂.length + 2 := by
    change (D.legs (x.succAbove i₀)).length = _
    simp [hl, P]; omega
  set M' : Fin m → ℕ := fun i => if i = i₀ then M i - 1 else M i
  have hx1 : M' i₀ + 1 = M i₀ := by simp [M']; omega
  have hne : ∀ i, i ≠ i₀ → M' i = M i := fun i h => by simp [M', h]
  have hP : P + 1 < M i₀ := by omega
  obtain ⟨E, h1, h2, h3⟩ := Canon.FiniteType.LMO.exists_insertion M M' i₀ P
    (Nat.lt_of_succ_lt hP) hx1 hne
  set w := removedPlaces x D
  have hw : ∀ (i : Fin m) (l : ℕ) (h : l < M i),
      ((w ⟨i, ⟨l, h⟩⟩ : {l : D.L // l ∉ D.legs x}) : D.L) = (D.legs (x.succAbove i))[l] :=
    fun _ _ _ => rfl
  have ha : w ⟨i₀, ⟨P, Nat.lt_of_succ_lt hP⟩⟩ = a :=
    Subtype.ext ((hw _ _ _).trans ((List.getElem_of_eq hl _).trans (by simp [P, a])))
  have hb : w ⟨i₀, ⟨P + 1, hP⟩⟩ = b :=
    Subtype.ext ((hw _ _ _).trans ((List.getElem_of_eq hl _).trans (by simp [P, b])))
  have hnot : ∀ z, w (E (Sum.inl z)) ≠ a := fun z h => by
    have := E.injective (w.injective (h.trans (ha.symm.trans (congrArg w (h2 0).symm))))
    simp at this
  let w' : (Σ i, Fin (M' i)) ≃ {z : {l : D.L // l ∉ D.legs x} // z ≠ a} :=
    Equiv.ofBijective (fun z => ⟨w (E (Sum.inl z)), hnot z⟩)
      ⟨fun z z' h => Sum.inl_injective (E.injective (w.injective (congrArg Subtype.val h))),
        fun l => by
          obtain ⟨z | j, hz⟩ := (E.trans w).surjective l.1
          · exact ⟨z, Subtype.ext hz⟩
          · exact absurd (hz.symm.trans ((congrArg w (h2 j)).trans ha)) l.2⟩
  have hperm : relativeValue R κ x (D.permLegs (Equiv.swap p q)) δ n =
      glueKeep (fun _ : Unit => κ x) δ (mapLegsCls R (w.trans (Equiv.swap a b))
          (Canon.FiniteType.LMO.circleForests R n M)) (keptPlacing x D)
        (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R))) := by
    refine (relativeValue_eq_glueKeep x (D.permLegs (Equiv.swap p q)) δ (splitKept x D)
      (w.trans (Equiv.swap a b)) (keptPlacing x D) (fun i => ?_) ?_).symm
    · change (List.ofFn fun l => ((Equiv.swap a b (w ⟨i, l⟩) :
        {l : D.L // l ∉ D.legs x}) : D.L)) ~r (D.legs (x.succAbove i)).map (Equiv.swap p q)
      conv_rhs => rw [← D.ofFn_legPlaces (x.succAbove i), List.map_ofFn]
      exact (congrArg List.ofFn (funext fun l =>
        (Subtype.val_injective.swap_apply a b (w ⟨i, l⟩)).symm)) ▸ List.IsRotated.refl _
    · refine SiteKind.SameLegs.of_eq _ ?_
      change _ = (D.legs x).map (Equiv.swap p q)
      rw [_root_.LMO.map_swap_of_notMem hx.1 hx.2]
      exact List.attach_map_subtype_val _
  have hwb : w' ⟨i₀, ⟨P, by omega⟩⟩ = ⟨b, hab.symm⟩ := Subtype.ext (Subtype.ext (by
    change (w (E (Sum.inl _)) : D.L) = q
    rw [h1, show Canon.FiniteType.LMO.insertPoint hx1 P _ (Sum.inl _) =
      (⟨if P < P then P else P + 1, by simp; omega⟩ : Fin (M i₀)) from rfl]
    simp [hw, hl, P]))
  have hkey : mapLegsCls R (addBack a) (attachCls R (⟨b, hab.symm⟩ : {z // z ≠ a})
      (mapLegsCls R w' (Canon.FiniteType.LMO.circleForests R n M'))) =
      removedForests R x D n -
        mapLegsCls R (w.trans (Equiv.swap a b)) (Canon.FiniteType.LMO.circleForests R n M) := by
    rw [← hwb, attachCls_mapLegs, mapLegsCls_trans,
      show (w'.sumCongr (Equiv.refl (Fin 1))).trans (addBack a) = E.trans w from Equiv.ext (by
        rintro (z | j)
        · rfl
        · exact ha.symm.trans (congrArg w (h2 j).symm)),
      ← mapLegsCls_trans, ← Canon.FiniteType.LMO.circleForests_sub_swap M M' i₀ P hP hx1 hne E
        h1 h2 h3, map_sub, mapLegsCls_trans]
    congr 3
    refine Equiv.ext fun z => ?_
    simp only [Equiv.trans_apply, ← ha, ← hb, w.injective.swap_apply]
  let π : {l : D.L // l ≠ p} ≃ {l : D.L // l ≠ q} :=
    (Equiv.swap p q).subtypeEquiv fun l => by
      rw [Ne, Ne, ← Equiv.apply_eq_iff_eq (Equiv.swap p q) (x := l), Equiv.swap_apply_left]
  have hpa : splitKept x D p = Sum.inl a := ((splitKept x D).eq_symm_apply).1 rfl
  have hqb : splitKept x D q = Sum.inl b := ((splitKept x D).eq_symm_apply).1 rfl
  let ε := (splitKept x D).subtypeEquiv (p := fun l => l ≠ p) (q := fun l => l ≠ Sum.inl a)
    fun l => by rw [← hpa]; exact (splitKept x D).injective.ne_iff.symm
  let e' := π.symm.trans (ε.trans (TangleDiagram.subtypeSumLeft _ a))
  have hfuse : relativeValue R κ x (D.fuse p q hpq) δ n =
      glueKeep (fun _ : Unit => κ x) δ
        (mapLegsCls R w' (Canon.FiniteType.LMO.circleForests R n M')) (keptPlacing x D)
        (mapLegsCls R e' (Space.legged R _ ((D.fuse p q hpq).graph.cls R))) := by
    refine (relativeValue_eq_glueKeep x (D.fuse p q hpq) δ e' w' (keptPlacing x D)
      (fun i => ?_) ?_).symm
    · suffices h : (List.ofFn fun l => e'.symm (Sum.inl (w' ⟨i, l⟩))) =
          (D.fuse p q hpq).legs (x.succAbove i) from h ▸ List.IsRotated.refl _
      apply List.map_injective_iff.2 Subtype.val_injective
      rw [_root_.LMO.map_val_fuse_legs, List.map_ofFn]
      change (List.ofFn fun l => Equiv.swap p q
        ((w (E (Sum.inl ⟨i, l⟩)) : {l : D.L // l ∉ D.legs x}) : D.L)) = _
      by_cases hi : i = i₀
      · subst hi
        have he : (List.ofFn fun l : Fin (M' i) =>
            ((w (E (Sum.inl ⟨i, l⟩)) : {l : D.L // l ∉ D.legs x}) : D.L)) =
              l₁ ++ q :: l₂ := by
          have h' : (D.legs (x.succAbove i)).eraseIdx P = l₁ ++ q :: l₂ := by
            rw [hl, List.eraseIdx_append_of_length_le le_rfl]
            simp
          rw [← h']
          refine List.ext_getElem ?_ fun l hl1 hl2 => ?_
          · rw [List.length_ofFn, List.length_eraseIdx_of_lt (by rw [hl]; simp [P])]
            change _ = M i - 1
            omega
          · rw [List.getElem_ofFn, h1, show Canon.FiniteType.LMO.insertPoint hx1 P _ (Sum.inl _) =
              (⟨if l < P then l else l + 1, by
                simp at hl1; split_ifs <;> omega⟩ : Fin (M i)) from rfl, hw,
              List.getElem_eraseIdx]
            split_ifs <;> rfl
        have hnd := D.legs_nodup (x.succAbove i)
        rw [hl] at hnd
        simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
        have n1 : p ∉ l₁ ∧ q ∉ l₁ := ⟨fun h => hnd.2.2 p h p (Or.inl rfl) rfl,
          fun h => hnd.2.2 q h q (Or.inr (Or.inl rfl)) rfl⟩
        have n2 : p ∉ l₂ ∧ q ∉ l₂ := ⟨fun h => hnd.2.1.1 (Or.inr h), hnd.2.1.2.1⟩
        rw [hl, show (List.ofFn fun l : Fin (M' i) => Equiv.swap p q
            ((w (E (Sum.inl ⟨i, l⟩)) : {l : D.L // l ∉ D.legs x}) : D.L)) =
              (List.ofFn fun l : Fin (M' i) =>
                ((w (E (Sum.inl ⟨i, l⟩)) : {l : D.L // l ∉ D.legs x}) : D.L)).map
                (Equiv.swap p q) from (List.map_ofFn (f := fun l : Fin (M' i) =>
            ((w (E (Sum.inl ⟨i, l⟩)) : {l : D.L // l ∉ D.legs x}) : D.L))
            (g := Equiv.swap p q)).symm, he, List.map_append, List.map_cons,
          _root_.LMO.map_swap_of_notMem n1.1 n1.2,
          _root_.LMO.map_swap_of_notMem n2.1 n2.2, Equiv.swap_apply_right, List.filter_append,
          List.filter_cons_of_pos (by simpa using hpq), List.filter_cons_of_neg (by simp),
          List.filter_eq_self.2 fun z hz => by simpa using fun e : z = q => n1.2 (e ▸ hz),
          List.filter_eq_self.2 fun z hz => by simpa using fun e : z = q => n2.2 (e ▸ hz)]
      · have hi' := hoff _ (fun e => hi (Fin.succAbove_right_injective e))
        rw [List.filter_eq_self.2 fun z hz => by simpa using fun e : z = q => hi'.2 (e ▸ hz)]
        refine List.ext_getElem (by rw [List.length_ofFn, hne i hi]; rfl) fun l hl1 hl2 => ?_
        rw [List.getElem_ofFn, h3 i hi]
        change Equiv.swap p q (D.legs (x.succAbove i))[l] = _
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hi'.1 (e ▸ List.getElem_mem hl2))
          fun e => hi'.2 (e ▸ List.getElem_mem hl2)
    · refine SiteKind.SameLegs.of_eq _ (List.map_injective_iff.2 Subtype.val_injective ?_)
      rw [_root_.LMO.map_val_fuse_legs, List.filter_eq_self.2 fun z hz => by
        simpa using fun e : z = q => hx.2 (e ▸ hz)]
      refine List.map_map.trans ?_
      conv_rhs => rw [← _root_.LMO.map_swap_of_notMem (u := D.legs x) hx.1 hx.2,
        ← List.attach_map_subtype_val (D.legs x), List.map_map]
      rfl
  have hgraph : mapLegsCls R e' (Space.legged R _ ((D.fuse p q hpq).graph.cls R)) =
      mapLegsCls R (TangleDiagram.subtypeSumLeft _ a) (fuseLegsCls R (Sum.inl_injective.ne hab)
        (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R)))) := by
    refine (congrArg (mapLegsCls R e')
      (_root_.LMO.legged_fuse (R := R) D hpq π fun _ => rfl)).trans ?_
    rw [fuseLegsCls_relabel (splitKept x D) hpq hpa hqb]
    refine (mapLegsCls_trans _ _ _).trans (Eq.trans ?_ (mapLegsCls_trans _ _ _).symm)
    exact congrArg (fun f => mapLegsCls R f _) (Equiv.ext fun z => by simp [e', ε])
  refine hfuse.trans ((congrArg _ hgraph).trans ?_)
  rw [hperm, relativeValue]
  simp only [glueKeep, LinearMap.comp_apply]
  rw [partialPairCls_fuseLegsCls δ hab, hkey, map_sub, LinearMap.sub_apply, map_sub, map_sub]

/-- The value respects STU at the kept site. -/
theorem relativeValue_stu_self (hx : κ x = SiteKind.interval ∨ κ x = SiteKind.circle)
    (D : TangleDiagram (Fin (m + 1))) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    relativeValue R κ x (D.fuse p q hpq) δ n =
      relativeValue R κ x D δ n -
        relativeValue R κ x (D.permLegs (Equiv.swap p q)) δ n := by
  classical
  have hpm : p ∈ D.legs x := by simp [hl]
  have hqm : q ∈ D.legs x := by simp [hl]
  set a : {l : D.L // l ∈ D.legs x} := ⟨p, hpm⟩
  set b : {l : D.L // l ∈ D.legs x} := ⟨q, hqm⟩
  have hab : a ≠ b := fun h => hpq (congrArg Subtype.val h)
  set w := removedPlaces x D
  have hoff : ∀ z : {l : D.L // l ∉ D.legs x}, Equiv.swap p q z.1 = z.1 := fun z =>
    Equiv.swap_apply_of_ne_of_ne (fun e => z.2 (e ▸ hpm)) fun e => z.2 (e ▸ hqm)
  have hperm : relativeValue R κ x (D.permLegs (Equiv.swap p q)) δ n =
      glueKeep (fun _ : Unit => κ x) δ (removedForests R x D n)
        ((keptPlacing x D).map (Equiv.swap a b))
        (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R))) := by
    refine (relativeValue_eq_glueKeep x (D.permLegs (Equiv.swap p q)) δ (splitKept x D)
      w ((keptPlacing x D).map (Equiv.swap a b)) (fun i => ?_) ?_).symm
    · change _ ~r (D.legs (x.succAbove i)).map (Equiv.swap p q)
      conv_rhs => rw [← D.ofFn_legPlaces (x.succAbove i), List.map_ofFn]
      exact (congrArg List.ofFn (funext fun l => hoff (w ⟨i, l⟩))) ▸ List.IsRotated.refl _
    · refine SiteKind.SameLegs.of_eq _ ?_
      change ((D.legs x).attach.map (Equiv.swap a b)).map _ = (D.legs x).map (Equiv.swap p q)
      conv_rhs => rw [← List.attach_map_subtype_val (D.legs x), List.map_map]
      refine List.map_map.trans ?_
      exact List.map_congr_left fun z _ => (Subtype.val_injective.swap_apply a b z).symm
  let π : {l : D.L // l ≠ p} ≃ {l : D.L // l ≠ q} :=
    (Equiv.swap p q).subtypeEquiv fun l => by
      rw [Ne, Ne, ← Equiv.apply_eq_iff_eq (Equiv.swap p q) (x := l), Equiv.swap_apply_left]
  let πB : {l : {l : D.L // l ∈ D.legs x} // l ≠ a} ≃ {l // l ≠ b} :=
    (Equiv.swap a b).subtypeEquiv fun l => by
      rw [Ne, Ne, ← Equiv.apply_eq_iff_eq (Equiv.swap a b) (x := l), Equiv.swap_apply_left]
  have hpa : splitKept x D p = Sum.inr a := ((splitKept x D).eq_symm_apply).1 rfl
  have hqb : splitKept x D q = Sum.inr b := ((splitKept x D).eq_symm_apply).1 rfl
  let ε := (splitKept x D).subtypeEquiv (p := fun l => l ≠ p) (q := fun l => l ≠ Sum.inr a)
    fun l => by rw [← hpa]; exact (splitKept x D).injective.ne_iff.symm
  let e' := π.symm.trans (ε.trans (TangleDiagram.subtypeSumRight _ a))
  let k := ((keptPlacing x D).fuse b).map πB.symm
  have hfuse : relativeValue R κ x (D.fuse p q hpq) δ n =
      glueKeep (fun _ : Unit => κ x) δ (removedForests R x D n) k
        (mapLegsCls R e' (Space.legged R _ ((D.fuse p q hpq).graph.cls R))) := by
    refine (relativeValue_eq_glueKeep x (D.fuse p q hpq) δ e' w k (fun i => ?_) ?_).symm
    · suffices h : (List.ofFn fun l => e'.symm (Sum.inl (w ⟨i, l⟩))) =
          (D.fuse p q hpq).legs (x.succAbove i) from h ▸ List.IsRotated.refl _
      apply List.map_injective_iff.2 Subtype.val_injective
      rw [_root_.LMO.map_val_fuse_legs, List.filter_eq_self.2 fun z hz => by
        simpa using fun e : z = q => D.legs_disjoint _ x (Fin.succAbove_ne x i) hz (e ▸ hqm),
        List.map_ofFn]
      conv_rhs => rw [← D.ofFn_legPlaces (x.succAbove i)]
      exact congrArg List.ofFn (funext fun l => hoff (w ⟨i, l⟩))
    · refine SiteKind.SameLegs.of_eq _ (List.map_injective_iff.2 Subtype.val_injective ?_)
      rw [_root_.LMO.map_val_fuse_legs]
      refine (List.map_map.trans List.map_map).trans ?_
      have hk : (((keptPlacing x D).fuse b).legs ()).map (Subtype.val ∘ Subtype.val) =
          (D.legs x).filter (· ≠ q) := by
        rw [← List.map_map, Placing.map_val_fuse_legs]
        conv_rhs => rw [← List.attach_map_subtype_val (D.legs x), List.filter_map]
        exact congrArg (List.map Subtype.val)
          (List.filter_congr fun z _ => by simp [b, Subtype.ext_iff])
      rw [← hk]
      refine List.map_congr_left fun z _ => ?_
      change Equiv.swap p q ((Equiv.swap a b).symm z.1).1 = z.1.1
      rw [Equiv.symm_swap, ← Subtype.val_injective.swap_apply a b z.1,
        Equiv.swap_apply_self]
  have hT : (D.legs x).attach.map Subtype.val = l₁ ++ p :: q :: l₂ :=
    (List.attach_map_subtype_val _).trans hl
  obtain ⟨l₁', l', hl', rfl, hr⟩ := List.map_eq_append_iff.1 hT
  obtain ⟨a', l'', rfl, ha', hr⟩ := List.map_eq_cons_iff.1 hr
  obtain ⟨b', l₂', rfl, hb', rfl⟩ := List.map_eq_cons_iff.1 hr
  obtain rfl : a' = a := Subtype.ext ha'
  obtain rfl : b' = b := Subtype.ext hb'
  have hgraph : mapLegsCls R e' (Space.legged R _ ((D.fuse p q hpq).graph.cls R)) =
      mapLegsCls R (TangleDiagram.subtypeSumRight _ a) (fuseLegsCls R (Sum.inr_injective.ne hab)
        (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R)))) := by
    refine (congrArg (mapLegsCls R e')
      (_root_.LMO.legged_fuse (R := R) D hpq π fun _ => rfl)).trans ?_
    rw [fuseLegsCls_relabel (splitKept x D) hpq hpa hqb]
    refine (mapLegsCls_trans _ _ _).trans (Eq.trans ?_ (mapLegsCls_trans _ _ _).symm)
    exact congrArg (fun f => mapLegsCls R f _) (Equiv.ext fun z => by simp [e', ε])
  refine hfuse.trans ((congrArg _ hgraph).trans ?_)
  rw [hperm, relativeValue]
  simp only [glueKeep, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← fuseLegsCls_partialPairCls δ hab,
    ← Placing.classOn_map_relabelLegs R _ k πB,
    Placing.classOn_sub_classOn_swap_eq (keptPlacing x D) (s := ())
      (κ := fun _ : Unit => κ x) hx hab hl' πB (fun _ => rfl), LinearEquiv.apply_symm_apply]
  have hkp : k.map πB = (keptPlacing x D).fuse b :=
    Placing.ext fun u => by simp [k, Placing.map, Function.comp_def]
  rw [hkp]
  refine congrArg _ ((Space.legged R _).injective ?_)
  rw [Space.legged_relabelLegs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Relations

variable (R κ) in
/-- **The map `ι_n` with the site `x` kept**: the other sites of a diagram on intervals and
circles are replaced by forests glued to the legs, a circle without vertices counting as `δ`. -/
def relativeIota (δ : R) (n : ℕ) (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) :
    TangleSpace R κ →ₗ[R] TangleSpace R (fun _ : Unit => κ x) :=
  TangleSpace.lift (fun D => relativeValue R κ x D δ n)
    (fun _ _ h => relativeValue_iso x δ n hκ h)
    (fun D v _ _ hij => relativeValue_swapSlots x δ n D v hij)
    (fun D v w hD h => relativeValue_ihx x δ n D v w hD h)
    (fun D s l₁ l₂ p q hpq _ hl => by
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove x s
      · exact relativeValue_stu_self _ δ n (hκ _) D l₁ l₂ p q hpq hl
      · exact relativeValue_stu_of_ne x δ n D i l₁ l₂ p q hpq hl)
    (fun _ s _ hs _ => by rcases hκ s with h | h <;> rw [h] at hs <;> cases hs)

/-- The map on a diagram. -/
theorem relativeIota_of (δ : R) (n : ℕ)
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (D : TangleDiagram (Fin (m + 1))) :
    relativeIota R κ x δ n hκ (TangleSpace.of R κ D) = relativeValue R κ x D δ n :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- The map on a placed class, in any numbering that agrees with the placing site by site. -/
theorem relativeIota_classOn (δ : R) (n : ℕ)
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {L A B : Type} [Fintype L]
    [DecidableEq L] [Fintype A] [Fintype B] [DecidableEq B] (p : Placing (Fin (m + 1)) L)
    (e : L ≃ A ⊕ B) {a : Fin m → ℕ} (w : (Σ i, Fin (a i)) ≃ A) (q : Placing Unit B)
    (hw : ∀ i, (List.ofFn fun l => e.symm (.inl (w ⟨i, l⟩))) ~r p.legs (x.succAbove i))
    (hq : (κ x).SameLegs ((q.legs ()).map fun b => e.symm (.inr b)) (p.legs x))
    (u : LeggedSpace R L) :
    relativeIota R κ x δ n hκ (p.classOn R κ ((Space.legged R L).symm u)) =
      glueKeep (fun _ : Unit => κ x) δ
        (mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n a)) q (mapLegsCls R e u) := by
  classical
  refine LinearMap.congr_fun (f := relativeIota R κ x δ n hκ ∘ₗ p.classOn R κ ∘ₗ
      (Space.legged R L).symm.toLinearMap) (g := glueKeep _ δ _ q ∘ₗ mapLegsCls R e)
    (LeggedGraph.hom_ext fun k G => ?_) u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Space.legged_symm_cls, Placing.classOn_cls]
  split_ifs with hG
  · rw [relativeIota_of, ← relativeValue_eq_glueKeep x _ δ e w q hw hq]
    refine congrArg _ (congrArg _ ?_)
    exact (Space.legged_cls _).trans (congrArg _ (Diagram.toLegged_ofLegged G))
  · rw [map_zero, mapLegsCls_cls, glueKeep_cls_eq_zero]
    obtain ⟨C, hC₀, hC⟩ := hasClosedPart_of_not_linked _ hG
    refine ⟨C, hC₀, fun v hv i => ?_⟩
    obtain ⟨v', j, hv', h⟩ := hC v hv i
    refine ⟨v', j, hv', (map_mate _ _ (.inl (v, i))).trans ?_⟩
    rw [show G.mate (Sum.inl (v, i)) = Sum.inl (v', j) from h]
    rfl

end SkeinStructure.NullType

end
