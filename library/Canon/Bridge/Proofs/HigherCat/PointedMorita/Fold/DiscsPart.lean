import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRule
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Boundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.GridPart

/-!
# Simplices of little discs allowed by a rule

Pairs of a simplex of little discs and a chain in the category of a rule, all of whose values are
allowed over the chain, lie over the category by a trivial fibration. So maps into the category
lift to little discs, and two lifts are homotopic.

## Main definitions

* `Canon.LittleDiscs.DiscRule.part`

## Main results

* `Canon.LittleDiscs.DiscRule.rlp_partBase`
* `Canon.LittleDiscs.DiscRule.exists_lift`
* `Canon.LittleDiscs.DiscRule.exists_homotopy`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)
open SimplicialNerve HornFilling
open SSet.modelCategoryQuillen

namespace Canon.LittleDiscs.DiscRule

variable {n : ℕ} {J : Type} [SmallCategory J] {G : J ⥤ SegalGamma} (R : DiscRule n G)

section maps

variable {A A' B B' C : J} {X X' Y Y' Z : SegalGamma} {L : SimplexCategoryᵒᵖ}

theorem maps_congr {f : A ⟶ B} {f' : A' ⟶ B'} (hA : A = A') (hB : B = B') (hf : f ≍ f')
    {hX : X = G.obj A} {hY : Y = G.obj B}
    (hX' : X' = G.obj A') (hY' : Y' = G.obj B')
    {φ : (homSpace n X Y).obj L} {φ' : (homSpace n X' Y').obj L} (hφ : φ ≍ φ')
    (h : φ ∈ (R.maps f X Y hX hY).obj L) : φ' ∈ (R.maps f' X' Y' hX' hY').obj L := by
  subst hA hB hX hY hX' hY'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hφ
  exact h

theorem map_heq_of_mem_maps {f : A ⟶ B} {hX : X = G.obj A}
    {hY : Y = G.obj B} {φ : (homSpace n X Y).obj L}
    (h : φ ∈ (R.maps f X Y hX hY).obj L) :
    RectilinearFamily.map φ ≍ G.map f := by
  subst hX hY
  exact heq_of_eq (IsFamily.map_eq h)

theorem comp_mem_maps {f : A ⟶ B} {g : B ⟶ C} {hX : X = G.obj A}
    {hY : Y = G.obj B} {hZ : Z = G.obj C}
    {φ : (homSpace n X Y).obj L} {ψ : (homSpace n Y Z).obj L}
    (hφ : φ ∈ (R.maps f X Y hX hY).obj L) (hψ : ψ ∈ (R.maps g Y Z hY hZ).obj L) :
    RectilinearFamily.comp φ ψ ∈ (R.maps (f ≫ g) X Z hX hZ).obj L := by
  subst hX hY hZ
  exact IsFamily.comp hφ hψ

end maps

/-- The pairs of a simplex of little discs and a chain in the category of the rule whose
vertices have the finite pointed sets of the chain and whose values are allowed over its arrows. -/
def part : (nerve n ⊗ CategoryTheory.nerve J).Subcomplex where
  obj m := {z | ∃ hv : ∀ a, vertexIndex z.1 a =
      G.obj ((z.2 : ComposableArrows _ m.unop.len).obj a),
    ∀ a b (hab : a ≤ b) (L : SimplexCategoryᵒᵖ) (p : Chain.{0} a b L),
      (z.1.map (pt a) (pt b)).app L p ∈ (R.maps
        ((z.2 : ComposableArrows _ m.unop.len).map (homOfLE hab)) _ _ (hv a) (hv b)).obj L}
  map g _ h :=
    ⟨fun a ↦ h.1 (g.unop.toOrderHom a),
      fun _ _ hab L _ ↦ h.2 _ _ (g.unop.toOrderHom.monotone hab) L _⟩

/-- The chain of a simplex in the part of a rule. -/
noncomputable abbrev partBase :
    (R.part : SSet.{0}) ⟶ CategoryTheory.nerve J :=
  R.part.ι ≫ snd _ _

/-- The simplex of little discs of a simplex in the part of a rule. -/
noncomputable abbrev partDiscs : (R.part : SSet.{0}) ⟶ nerve n :=
  R.part.ι ≫ fst _ _

/-- The finite pointed sets under the part are those of the chain. -/
theorem part_toGamma :
    R.partDiscs ≫ toGamma n = R.partBase ≫ nerveMap G :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.hext (fun a ↦ z.2.1 a) fun _ _ h ↦
      R.map_heq_of_mem_maps (z.2.2 _ _ h.le _ _)

/-- The finite pointed sets of a map into the part are those of the chains it lifts. -/
theorem comp_part_toGamma {K : SSet.{0}} (s : K ⟶ (R.part : SSet.{0}))
    {b : K ⟶ CategoryTheory.nerve J} (hs : s ≫ R.partBase = b) :
    (s ≫ R.partDiscs) ≫ toGamma n = b ≫ nerveMap G := by
  rw [Category.assoc, R.part_toGamma, ← Category.assoc, hs]

/-- A vertex of the part over every object. -/
theorem exists_part_zero
    (c : ComposableArrows J 0) :
    ∃ z : (R.part : SSet.{0}) _⦋0⦌, z.1.2 = c := by
  let K₀ : CoherentInclusion (LittleDiscs n) (Fin 1) :=
    { obj := fun a ↦ LittleDiscs.of (G.obj (c.obj a))
      map := fun {a b} _ L ↦ (Subsingleton.elim a b) ▸ RectilinearFamily.id n _ L.unop.len
      map_restrict := fun {a b} _ _ _ _ ↦ by obtain rfl := Subsingleton.elim a b; rfl
      map_id := fun _ _ ↦ rfl
      map_comp := fun {a b d} _ _ L ↦ by
        obtain rfl := Subsingleton.elim a b
        obtain rfl := Subsingleton.elim a d
        exact (RectilinearFamily.id_comp _).symm }
  refine ⟨⟨(K₀.simplex (m := op ⦋0⦌) (𝟭 (Fin 1)), c), fun _ ↦ rfl, fun a b hab L p ↦ ?_⟩, rfl⟩
  obtain rfl := Subsingleton.elim (α := Fin 1) a b
  rw [show homOfLE hab = 𝟙 a from Subsingleton.elim _ _]
  erw [c.map_id]
  exact isFamily_id _ _

/-- An edge of the part over every arrow. -/
theorem exists_part_one
    (c : ComposableArrows J 1) :
    ∃ z : (R.part : SSet.{0}) _⦋1⦌, z.1.2 = c := by
  obtain ⟨φ, hφ⟩ := R.exists_isFamily (c.map' 0 1) 0
  let ψ (L : SimplexCategoryᵒᵖ) :=
    φ.comap (ContinuousMap.const (TopologicalSimplex L.unop.len) (stdSimplex.vertex 0))
  let K₀ : CoherentInclusion (LittleDiscs n) (Fin 2) :=
    { obj := fun a ↦ LittleDiscs.of (G.obj (c.obj a))
      map := fun {a b} h L ↦ match a, b, h with
        | 0, 0, _ => RectilinearFamily.id n _ L.unop.len
        | 0, 1, _ => ψ L
        | 1, 0, h => absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1, _ => RectilinearFamily.id n _ L.unop.len
      map_restrict := fun {a b} h _ _ _ ↦ match a, b, h with
        | 0, 0, _ => rfl
        | 0, 1, _ => rfl
        | 1, 0, h => absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1, _ => rfl
      map_id := fun a _ ↦ match a with
        | 0 => rfl
        | 1 => rfl
      map_comp := fun {a b d} h h' L ↦ by
        have := leOfHom h
        have := leOfHom h'
        fin_cases a <;> fin_cases b <;> fin_cases d <;>
          first
          | exact (RectilinearFamily.id_comp _).symm
          | exact (RectilinearFamily.comp_id _).symm
          | simp_all }
  refine ⟨⟨(K₀.simplex (m := op ⦋1⦌) (𝟭 (Fin 2)), c), fun _ ↦ rfl, fun a b hab L p ↦ ?_⟩, rfl⟩
  have hid : ∀ a : Fin 2, RectilinearFamily.id n (G.obj (c.obj a))
      L.unop.len ∈ (R.maps (c.map (𝟙 a)) _ _ rfl rfl).obj L := fun a ↦ by
    rw [c.map_id]
    exact isFamily_id _ _
  match a, b, hab with
  | 0, 0, _ => exact hid 0
  | 0, 1, _ => exact IsFamily.comap hφ _
  | 1, 0, hab => exact absurd hab (by decide)
  | 1, 1, _ => exact hid 1

section boundary

variable {d : ℕ} (g : (∂Δ[d] : SSet.{0}) ⟶ (R.part : SSet.{0}))

/-- A face of a boundary given in the part, on a set of vertices missing one, takes only
values allowed over the chain. -/
theorem boundaryFace_mem (c : ComposableArrows J d)
    (hc : ∀ {m} (x : (∂Δ[d] : SSet.{0}).obj m), (g.app m x).1.2 =
      (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙ c)
    {S : Finset (Fin (d + 1))} (hS : S.Nonempty) (h : ∃ j, j ∉ S) {a b : Fin (d + 1)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) {L : SimplexCategoryᵒᵖ} (p : Chain.{0} a b L)
    {X Y : SegalGamma} (hX : X = G.obj (c.obj a))
    (hY : Y = G.obj (c.obj b)) {φ : (homSpace n X Y).obj L}
    (hφ : ((boundaryFace (g ≫ R.partDiscs) hS h).map (pt a) (pt b)).app L p ≍ φ) :
    φ ∈ (R.maps (c.map (homOfLE hab)) X Y hX hY).obj L := by
  let r := retraction S hS
  let z := g.app (op ⦋d⦌) ⟨SSet.stdSimplex.objEquiv.symm r, retraction_mem_boundary hS h⟩
  have hz : z.1.2 = r.toOrderHom.monotone.functor ⋙ c := by
    refine (hc _).trans (congrArg (fun t : ⦋d⦌ ⟶ ⦋d⦌ ↦ t.toOrderHom.monotone.functor ⋙ c) ?_)
    exact Equiv.apply_symm_apply _ _
  have ea : r.toOrderHom a = a := retraction_apply_of_mem ha
  have eb : r.toOrderHom b = b := retraction_apply_of_mem hb
  refine R.maps_congr ((Functor.congr_obj hz a).trans (congrArg c.obj ea))
    ((Functor.congr_obj hz b).trans (congrArg c.obj eb)) ?_ hX hY hφ (z.2.2 a b hab L p)
  refine (Functor.hcongr_hom hz (homOfLE hab)).trans ?_
  have key : ∀ {a' b' : Fin (d + 1)} (_ : a' = a) (_ : b' = b) (f : a' ⟶ b'),
      c.map f ≍ c.map (homOfLE hab) := by
    rintro _ _ rfl rfl f
    exact heq_of_eq (congrArg c.map (Subsingleton.elim _ _))
  exact key ea eb _

end boundary

/-- A boundary in the part over a simplex of the category is filled there. -/
theorem exists_part_filler {d : ℕ} (g : (∂Δ[d] : SSet.{0}) ⟶ (R.part : SSet.{0}))
    (c : ComposableArrows J d)
    (hc : ∀ {m} (x : (∂Δ[d] : SSet.{0}).obj m), (g.app m x).1.2 =
      (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙ c) :
    ∃ z : (R.part : SSet.{0}) _⦋d⦌, z.1.2 = c ∧ ∀ (m : ℕ) (t : ⦋m⦌ ⟶ ⦋d⦌)
      (ht : SSet.stdSimplex.objEquiv.symm t ∈
        ((∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex)).obj (op ⦋m⦌)),
      ((R.part : SSet.{0}).map t.op z).1.1 = (g.app (op ⦋m⦌) ⟨_, ht⟩).1.1 := by
  let D := ForgetEnrichment SSet.{0} (LittleDiscs n)
  match d with
  | 0 =>
    obtain ⟨z, hz⟩ := R.exists_part_zero c
    exact ⟨z, hz, fun m t ht ↦ absurd (fun a ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) ht⟩
  | 1 =>
    obtain ⟨z, hz⟩ := R.exists_part_one c
    refine ⟨z, hz, fun m t ht ↦ ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, ∀ k, t.toOrderHom k ≠ j := by
      obtain ⟨j, hj⟩ := not_forall.1 ht
      exact ⟨j, fun k hk ↦ hj ⟨k, hk⟩⟩
    have hk : ∀ k, t.toOrderHom k = t.toOrderHom 0 := fun k ↦ by
      have := hj k
      have := hj 0
      generalize t.toOrderHom k = a, t.toOrderHom 0 = b at *
      fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
    let s : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (t.toOrderHom 0)
    let e : ⦋m⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋m⦌ ⦋0⦌ 0
    have ht' : e ≫ s = t := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k ↦ (hk k).symm))
    have hs : SSet.stdSimplex.objEquiv.symm s ∈
        ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex)).obj (op ⦋0⦌) := fun hsur ↦ by
      obtain ⟨_, hk'⟩ := hsur j
      exact hj 0 hk'
    have he : g.app (op ⦋m⦌) ⟨_, ht⟩ =
        (R.part : SSet.{0}).map e.op (g.app (op ⦋0⦌) ⟨_, hs⟩) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply g e.op ⟨_, hs⟩)
      exact congrArg (g.app (op ⦋m⦌)) (Subtype.ext
        (congrArg SSet.stdSimplex.objEquiv.symm ht'.symm))
    rw [he, ← ht']
    show (SimplicialNerve D).map (e ≫ s).op z.1.1 =
      (SimplicialNerve D).map e.op (g.app (op ⦋0⦌) ⟨_, hs⟩).1.1
    refine Eq.trans (ConcreteCategory.congr_hom ((SimplicialNerve D).map_comp s.op e.op) z.1.1) ?_
    refine congrArg ((SimplicialNerve D).map e.op) ?_
    let y := g.app (op ⦋0⦌) ⟨_, hs⟩
    let x := (R.part : SSet.{0}).map s.op z
    have ho : ∀ a : Fin 1, vertexIndex x.1.1 a = vertexIndex y.1.1 a := fun a ↦ by
      rw [x.2.1 a, y.2.1 a]
      refine congrArg _ (Functor.congr_obj ?_ a)
      show ((CategoryTheory.nerve J).map s.op z.1.2 : ComposableArrows _ 0) = _
      rw [hz]
      exact (hc ⟨_, hs⟩).symm
    refine ext_heq (fun a ↦ ho a.as.down) fun a b L p ↦ ?_
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain rfl := Subsingleton.elim (α := Fin 1) a b
    rw [show p = (CategoryTheory.Functor.const _).obj (𝟙 (pt.{0} a)) from chain_self_eq p]
    refine HEq.trans (heq_of_eq (congrArg (fun f ↦ f.app L PUnit.unit) (x.1.1.map_id (pt a)))) ?_
    exact (eId_heq (C := D) (ho a)).trans
      (heq_of_eq (congrArg (fun f ↦ f.app L PUnit.unit) (y.1.1.map_id (pt a)))).symm
  | k + 2 =>
    let σ₁ : (∂Δ[k + 2] : SSet.{0}) ⟶ SimplicialNerve D := g ≫ R.partDiscs
    have h₀ : (0 : Fin (k + 3)) < 1 := by simp
    have h₁ : (1 : Fin (k + 3)) < Fin.last (k + 2) := by simp [Fin.lt_def]
    have hv : ∀ a, (ForgetEnrichment.to SSet.{0}
        (vertexObj (hornPart σ₁ 1) h₀ h₁ a)).index = G.obj (c.obj a) := by
      intro a
      obtain ⟨j, -, hj⟩ := isSmall_singleton h₀ h₁ a
      rw [← boundaryFace_obj σ₁ h₀ h₁ (Finset.singleton_nonempty a) ⟨j, hj⟩
        (Finset.mem_singleton_self a)]
      refine (((g.app _ ⟨_, retraction_mem_boundary (Finset.singleton_nonempty a) ⟨j, hj⟩⟩).2.1
        a).trans ?_)
      refine congrArg _ ((Functor.congr_obj (hc ⟨_, retraction_mem_boundary
        (Finset.singleton_nonempty a) ⟨j, hj⟩⟩) a).trans ?_)
      refine congrArg c.obj ?_
      rw [Equiv.apply_symm_apply]
      exact retraction_apply_of_mem (Finset.mem_singleton_self a)
    let P : ∀ x y, (vertexObj (hornPart σ₁ 1) h₀ h₁ x ⟶[SSet.{0}]
        vertexObj (hornPart σ₁ 1) h₀ h₁ y).Subcomplex := fun x y ↦
      if h : x ≤ y then R.maps (c.map (homOfLE h)) _ _ (hv x) (hv y) else ⊥
    have hPle : ∀ {x y} (h : x ≤ y), P x y = R.maps (c.map (homOfLE h)) _ _ (hv x) (hv y) :=
      fun h ↦ dif_pos h
    have hle : ∀ {x y : Fin (k + 3)} {L} {f}, f ∈ (P x y).obj L → x ≤ y := fun {x y L f} hf ↦ by
      by_contra h
      rw [show P x y = ⊥ from dif_neg h] at hf
      exact hf
    obtain ⟨σ, hσ, hσe⟩ := exists_boundaryFiller σ₁ h₀ h₁ P
      (by rw [hPle (Fin.zero_le _)]; exact R.rlp_maps _ _ _)
      (fun {x y z L f g'} hf hg ↦ by
        have hxy := hle hf
        have hyz := hle hg
        rw [hPle hxy] at hf
        rw [hPle hyz] at hg
        rw [hPle (hxy.trans hyz), show homOfLE (hxy.trans hyz) = homOfLE hxy ≫ homOfLE hyz from rfl,
          c.map_comp]
        exact R.comp_mem_maps hf hg)
      (fun {x y L} j p hp ↦ by
        rw [hPle (le_of_chain p)]
        exact R.boundaryFace_mem g c hc _ _ (within_erase hp).left (within_erase hp).right _ p _ _
          (cast_heq _ _).symm)
    have hface : ∀ {S : Finset (Fin (k + 3))} (hS : S.Nonempty) (h : ∃ j, j ∉ S),
        (SimplicialNerve D).map (retraction S hS).op σ = boundaryFace σ₁ hS h := fun hS h ↦
      hσ _ _ (retraction_mem_boundary hS h)
    have hobj : ∀ a, σ.obj (pt a) = vertexObj (hornPart σ₁ 1) h₀ h₁ a := fun a ↦ by
      obtain ⟨j, -, hj⟩ := isSmall_singleton h₀ h₁ a
      rw [← boundaryFace_obj σ₁ h₀ h₁ (Finset.singleton_nonempty a) ⟨j, hj⟩
        (Finset.mem_singleton_self a), ← hface (Finset.singleton_nonempty a) ⟨j, hj⟩]
      exact congrArg (fun b ↦ σ.obj (pt b))
        (retraction_apply_of_mem (Finset.mem_singleton_self a)).symm
    have hv' : ∀ a, vertexIndex (n := n) (m := op ⦋k + 2⦌) σ a =
        G.obj (c.obj a) := fun a ↦
      (congrArg (fun o ↦ (ForgetEnrichment.to SSet.{0} o).index) (hobj a)).trans (hv a)
    refine ⟨⟨(σ, c), hv', fun a b hab L p ↦ ?_⟩, rfl, hσ⟩
    by_cases hex : a = 0 ∧ b = Fin.last _
    · obtain ⟨rfl, rfl⟩ := hex
      obtain ⟨φ, hφ, hσφ⟩ := hσe p
      rw [hPle (Fin.zero_le _)] at hφ
      exact R.maps_congr rfl rfl HEq.rfl (hv' 0) (hv' (Fin.last _)) hσφ.symm hφ
    · obtain ⟨j, hj⟩ : ∃ j, Avoids j p := by
        by_cases ha : a = 0
        · exact ⟨Fin.last _, fun _ hk ↦ hex ⟨ha, Fin.last_le_iff.1 (le_of_mem p hk).2⟩⟩
        · exact ⟨0, fun _ hk ↦ ha (Fin.le_zero_iff.1 (le_of_mem p hk).1)⟩
      have hw := within_erase hj
      refine R.boundaryFace_mem g c hc ⟨a, hw.left⟩ ⟨j, Finset.notMem_erase _ _⟩ hw.left hw.right
        hab p _ _ ?_
      exact (app_heq_of_eq (hface ⟨a, hw.left⟩ ⟨j, Finset.notMem_erase _ _⟩).symm p).trans
        (app_retraction_heq σ _ hw)

/-- **The part of a rule lies over its category by a trivial fibration.** -/
theorem rlp_partBase :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (R.partBase) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨d⟩
  refine ⟨fun {g v} sq ↦ ?_⟩
  let c : ComposableArrows J d := SSet.yonedaEquiv v
  have hv : ∀ {m} (x : (Δ[d] : SSet.{0}).obj m), v.app m x =
      (SSet.stdSimplex.objEquiv x).toOrderHom.monotone.functor ⋙ c := fun {m} x ↦
    (congrArg (fun w : Δ[d] ⟶ CategoryTheory.nerve J ↦ w.app m x)
      (SSet.yonedaEquiv.symm_apply_apply v)).symm.trans rfl
  have hw : (g ≫ R.partBase : (∂Δ[d] : SSet.{0}) ⟶ _) =
      (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι ≫ v := sq.w
  have hsq : ∀ {m} (x : (∂Δ[d] : SSet.{0}).obj m), (g.app m x).1.2 = v.app m x.1 := by
    intro m x
    have e := congrArg (fun k : (∂Δ[d] : SSet.{0}) ⟶ _ ↦ k.app m x) hw
    exact e
  obtain ⟨z, hz, hb⟩ := R.exists_part_filler g c fun x ↦ (hsq x).trans (hv x.1)
  let l : (Δ[d] : SSet.{0}) ⟶ (R.part : SSet.{0}) := SSet.yonedaEquiv.symm z
  have hl₁ : ∀ (m : ℕ) (x : (∂Δ[d] : SSet.{0}).obj (op ⦋m⦌)),
      (l.app (op ⦋m⦌) x.1).1.1 = (g.app (op ⦋m⦌) x).1.1 := fun m x ↦ by
    obtain ⟨x, hx⟩ := x
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    exact hb m t hx
  have hl₂ : ∀ {m} (x : (Δ[d] : SSet.{0}).obj m), (l.app m x).1.2 = v.app m x := fun {m} x ↦ by
    refine Eq.trans ?_ (hv x).symm
    show (CategoryTheory.nerve J).map (SSet.stdSimplex.objEquiv x).op z.1.2 = _
    rw [hz]
    rfl
  have hleft : (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι ≫ l = g := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨⟨k⟩⟩ := m
    have e₁ := hl₁ k x
    have e₂ := (hl₂ x.1).trans (hsq x).symm
    exact Subtype.ext (Prod.ext e₁ e₂)
  have hright : l ≫ R.partBase = v :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hl₂ x
  exact ⟨⟨{ l := l, fac_left := hleft, fac_right := hright }⟩⟩

variable {K : SSet.{0}}

/-- A map into the category of a rule lifts to the allowed simplices of little discs. -/
theorem exists_lift (b : K ⟶ CategoryTheory.nerve J) :
    ∃ s : K ⟶ (R.part : SSet.{0}), s ≫ R.partBase = b :=
  SSet.exists_hom_of_rlp R.rlp_partBase b

/-- Two lifts of one map into the category of a rule are homotopic over it, so their simplices of
little discs are homotopic over the finite pointed sets. -/
theorem exists_homotopy {b : K ⟶ CategoryTheory.nerve J} (s s' : K ⟶ (R.part : SSet.{0}))
    (hs : s ≫ R.partBase = b) (hs' : s' ≫ R.partBase = b) :
    ∃ H : K ⊗ (Δ[1] : SSet.{0}) ⟶ nerve n,
      H ≫ toGamma n = fst _ _ ≫ b ≫ nerveMap G ∧
      SSet.ι₀ ≫ H = s ≫ R.partDiscs ∧ SSet.ι₁ ≫ H = s' ≫ R.partDiscs := by
  obtain ⟨η, hη⟩ := SSet.exists_homotopy_of_rlp R.rlp_partBase (f := s) (g := s')
    (SSet.Homotopy.constant b) hs hs'
  refine ⟨η.h ≫ R.partDiscs, ?_, ?_, ?_⟩
  · exact (R.comp_part_toGamma _ hη).trans (Category.assoc _ _ _)
  · rw [← Category.assoc, η.h₀]
  · rw [← Category.assoc, η.h₁]

/-- The pairs which are grids over chains of multi-simplices lie in the part of the grid rule. -/
noncomputable def ofGridPart (n : ℕ) :
    (gridPart n : SSet.{0}) ⟶ ((grid n).part : SSet.{0}) :=
  SSet.Subcomplex.lift (gridPart n).ι (by
    rintro m _ ⟨z, rfl⟩
    refine ⟨z.2.1, fun a b hab L p ↦ ?_⟩
    have key : ∀ {X Y : SegalGamma} {A B : (MultiSimplex n)ᵒᵖ} {f : A ⟶ B}
        (hX : X = (SegalGamma.ofSimplices n).obj A) (hY : Y = (SegalGamma.ofSimplices n).obj B)
        {φ : (homSpace n X Y).obj L}, φ ∈ (gridMaps f X Y hX hY).obj L →
        φ ∈ ((grid n).maps f X Y hX hY).obj L := fun {X Y A B f} hX hY {φ} hφ ↦ by
      subst hX hY
      exact isFamily_grid_iff.2 hφ
    exact key _ _ (z.2.2 a b hab L p))

theorem ofGridPart_base : ofGridPart n ≫ (grid n).partBase = gridPartBase n := rfl

end Canon.LittleDiscs.DiscRule
