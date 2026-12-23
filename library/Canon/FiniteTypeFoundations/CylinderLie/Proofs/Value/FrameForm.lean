/-
The lowest terms of frame forms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.SurgeryMap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Value.SlotCap
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutGluing
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FramePairing
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorAssembly

/-!
# The lowest terms of frame forms

A form of degree `k` is a slot cap in a frame.  Its value begins with the class of the braid at
the chords, glued into the struts of the linking numbers of the frame.  So the value of a cut of
a coloured graph has the graph as its lowest term.

## Main results

* `CylinderLie.component_value_frameForm`: the lowest term of a frame form.
* `CylinderLie.apply_cutValue`: the lowest term of the value of a cut.
* `CylinderLie.cutValue_spec`: the values of cuts in classes of forms.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi StrandChord SymplecticJacobi Braid ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g m : ℕ}

/-- The transported part of internal degree `k` of a series, as a linear map. -/
def lowestTerm (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) (k : ℕ) :
    JacobiSeries ℚ (Fin g ⊕ Fin g) →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g) :=
  Space.chiInverseSPhi ω rationalMeridian rationalParallel ∘ₗ
    (∑ d ∈ Finset.range (2 * k + 1), GradedCompletion.component _ d) ∘ₗ
      JacobiSeries.iDegreePart ℚ _ k

theorem lowestTerm_apply (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) (k : ℕ)
    (s : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    lowestTerm ω k s =
      (Series.chiInverseSPhi ω rationalMeridian rationalParallel s).component k := by
  simp only [lowestTerm, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rfl

/-- The class of a braid at the chords, read without the orders of its legs, as a series with the
leaves as glued colours. -/
def slotSeries (m k : ℕ) : DrinfeldKohnoLieAlgebra ℚ m →ₗ[ℚ] JacobiSeries ℚ (Empty ⊕ Fin m) :=
  GradedCompletion.ofHomogeneous _ (k + 1) ∘ₗ
    LinearMap.codRestrict _ (DiagramSpace.degreeProj (k + 1) ∘ₗ
      (DiagramSpace.recolour ℚ Sum.inr).toLinearMap ∘ₗ openVertexPart (Fin m) k ∘ₗ
        (chordMap m).toLinearMap) fun _ => DiagramSpace.degreeProj_mem _ _

theorem component_slotSeries (k n : ℕ) (x : DrinfeldKohnoLieAlgebra ℚ m) :
    GradedCompletion.component _ n (slotSeries m k x) =
      if n = k + 1 then DiagramSpace.degreeProj (k + 1)
        (DiagramSpace.recolour ℚ Sum.inr (openVertexPart (Fin m) k (chordMap m x))) else 0 :=
  GradedCompletion.component_ofHomogeneous _ _ _

/-- The lowest term of the frame at `col` with a class in its slot. -/
def frameTerm (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) (k : ℕ)
    (col : Fin m → LeafSite g m) :
    DrinfeldKohnoLieAlgebra ℚ m →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g) :=
  lowestTerm ω k ∘ₗ (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)).toLinearMap ∘ₗ
    JacobiSeries.pairing ℚ (Fin g ⊕ Fin g) Empty (Fin m)
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • (siteMatrix col).map (Int.cast : ℤ → ℚ))) ∘ₗ
        slotSeries m k

/-- The part with `k` vertices of a series without struts has no struts. -/
theorem iDegreePart_mem_substantial {C : Type} {T : Set C} {x : JacobiSeries ℚ C}
    (hx : x ∈ JacobiSeries.substantial ℚ T) (k : ℕ) :
    JacobiSeries.iDegreePart ℚ C k x ∈ JacobiSeries.substantial ℚ T := by
  refine JacobiSeries.mem_substantial.mpr fun d => ?_
  rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL]
  have h := JacobiSeries.mem_substantial.mp hx d
  generalize GradedCompletion.component _ d x = u at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨p, q, G, col, hG, rfl⟩ := ha
    rw [DiagramSpace.keep_of]
    split_ifs
    · exact DiagramSpace.of_mem_substantialPart hG
    · exact zero_mem _

/-- The part of internal degree `j` of the part of internal degree `k`. -/
theorem iDegreePart_iDegreePart {C : Type} (j k : ℕ) (x : JacobiSeries ℚ C) :
    JacobiSeries.iDegreePart ℚ C j (JacobiSeries.iDegreePart ℚ C k x) =
      if j = k then JacobiSeries.iDegreePart ℚ C k x else 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL,
    apply_ite (GradedCompletion.component (DiagramSpace.degreePart ℚ C) d), map_zero]
  simp only [JacobiSeries.iDegreePart, GradedCompletion.component_mapL]
  generalize GradedCompletion.component _ d x = u
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)))
    (g := if j = k then DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) else 0)
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) u |>.trans ?_
  · split_ifs with h <;> simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
    · subst h
      split_ifs with h'
      · rw [DiagramSpace.keep_of, if_pos h']
      · rw [map_zero]
    · split_ifs with h'
      · rw [DiagramSpace.keep_of, if_neg fun e => h (e.symm.trans h'), LinearMap.zero_apply]
      · rw [map_zero, LinearMap.zero_apply]
  · split_ifs <;> rfl

/-- A series of i-filter `k` less its part of internal degree `k` has i-filter `k + 1`. -/
theorem sub_iDegreePart_mem_iFilter {C : Type} {k : ℕ} {x : JacobiSeries ℚ C}
    (hx : x ∈ JacobiSeries.iFilter ℚ C k) :
    x - JacobiSeries.iDegreePart ℚ C k x ∈ JacobiSeries.iFilter ℚ C (k + 1) := by
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
  intro j hj
  rw [map_sub, iDegreePart_iDegreePart]
  split_ifs with h
  · rw [h, sub_self]
  · rw [sub_zero, JacobiSeries.iDegreePart_eq_zero (by omega) hx]

/-- The identity beside a series is linear in the series. -/
theorem tensor_sub_right {g' f' f : ℕ} (S : TsA ℚ g f) (a b : TsA ℚ g' f') :
    TsA.tensor S (a - b) = TsA.tensor S a - TsA.tensor S b :=
  Subtype.ext (by simp [TsA.tensor, mul_sub])

/-- The difference of two composites with a frame, up to the next internal degree. -/
theorem comp_tensor_id_sub_mem_iFilter {k : ℕ} {a a₁ δ : TsA ℚ m 0}
    {z Y : TsA ℚ g (g + m)} (hδ : δ.1 ∈ JacobiSeries.iFilter ℚ _ k)
    (hd : (a - a₁ - δ).1 ∈ JacobiSeries.iFilter ℚ _ (k + 1))
    (hz : (z - Y).1 ∈ JacobiSeries.iFilter ℚ _ 1) :
    (TsA.comp (TsA.tensor (TsA.id ℚ g) a) z).1 -
        (TsA.comp (TsA.tensor (TsA.id ℚ g) a₁) z).1 -
        (TsA.comp (TsA.tensor (TsA.id ℚ g) δ) Y).1 ∈
      JacobiSeries.iFilter ℚ (ArcIndex g g) (k + 1) := by
  have h0 : (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ 0 := by simp [JacobiSeries.iFilter]
  have h1 : (TsA.comp (TsA.tensor (TsA.id ℚ g) a) z).1 -
        (TsA.comp (TsA.tensor (TsA.id ℚ g) a₁) z).1 -
        (TsA.comp (TsA.tensor (TsA.id ℚ g) δ) Y).1 =
      (TsA.comp (TsA.tensor (TsA.id ℚ g) (a - a₁ - δ)) z).1 +
        (TsA.comp (TsA.tensor (TsA.id ℚ g) δ) (z - Y)).1 := by
    simp only [tensor_sub_right, TsA.comp, Submodule.coe_sub, map_sub, LinearMap.sub_apply]
    abel
  rw [h1]
  refine add_mem ?_ ?_
  · exact TsA.iFilter_comp (a := k + 1) (b := 0)
      (by simpa using TsA.iFilter_tensor h0 hd) (by simp [JacobiSeries.iFilter])
  · exact TsA.iFilter_comp (a := k) (b := 1) (by simpa using TsA.iFilter_tensor h0 hδ) hz

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The lowest term of a frame form** of degree `k`. -/
theorem component_value_frameForm [NeZero (2 * m)] (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (hlink : ReadsLinking Φ)
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
    (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1)
    {col : Fin m → LeafSite g m}
    (hlinkR : ∀ R, IsFrame col R → R.HasLinking (frameLinking col))
    (htriv : ∀ R X₁, IsFrame col R → IsSlotCap (1 : BraidGroup m) X₁ →
      (withCap R X₁).1 = (idClass g).1)
    {k : ℕ} (hk : 1 ≤ k) {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m k) {u : Cylinder g}
    (hu : IsFrameForm col (c : BraidGroup m) u)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} (hω : IsIntersectionForm ω)
    {z : TsA ℚ g g} (hz : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) u.1 z) :
    (Series.chiInverseSPhi ω rationalMeridian rationalParallel z.1).component k =
      (-1 : ℚ) ^ k • frameTerm ω k col (infinitesimalClass ℚ k c) := by
  classical
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  obtain ⟨X₁, hX₁⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup m)) (one_mem _)
  rw [OneMemClass.coe_one] at hX₁
  set w := leftBracketedWord g with hwdef
  set wm := leftBracketedWord m with hwmdef
  have hw : w.length = g := length_word g
  have hwm : wm.length = m := length_word m
  have hx : (w * wm).length = g + m := by rw [NonAssocWord.length_mul, hw, hwm]
  obtain ⟨zR, hzR⟩ := hex hw hx R
  obtain ⟨a, ha⟩ := hex (g := m) (f := 0) hwm (v := 1) rfl X
  obtain ⟨a₁, ha₁⟩ := hex (g := m) (f := 0) hwm (v := 1) rfl X₁
  have hval : ∀ (Y : LagrangianClass m 0) (b : TsA ℚ m 0), IsLMOValue Φ wm 1 Y.1 b →
      IsLMOValue Φ w w (withCap R Y).1 (TsA.comp (TsA.tensor (TsA.id ℚ g) b) zR) := by
    intro Y b hb
    have h := IsLMOValue.tensor_class (a := idClass g) (b := Y) (hid (g := g) hw) hb
    rw [mul_one] at h
    exact hcomp hw hx hw R _ zR _ hzR h
  obtain rfl := huniq hw hw (withCap R X) z _ (hu ▸ hz) (hval X a ha)
  have he := huniq hw hw (withCap R X₁) _ (TsA.id ℚ g) (hval X₁ a₁ ha₁)
    ((htriv R X₁ hR hX₁).symm ▸ hid hw)
  obtain ⟨hfil, hparts⟩ := IsSlotCap.value_sub hA hΦ hlink huniq hk hwm hc hX hX₁ ha ha₁
  let δ : TsA ℚ m 0 := ⟨JacobiSeries.iDegreePart ℚ _ k (a.1 - a₁.1),
    iDegreePart_mem_substantial (sub_mem a.2 a₁.2) k⟩
  have hδ : δ.1 ∈ JacobiSeries.iFilter ℚ _ k := by
    simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
    intro j hj
    show JacobiSeries.iDegreePart ℚ _ j (JacobiSeries.iDegreePart ℚ _ k _) = 0
    rw [iDegreePart_iDegreePart, if_neg hj.ne]
  have hd : (a - a₁ - δ).1 ∈ JacobiSeries.iFilter ℚ _ (k + 1) :=
    sub_iDegreePart_mem_iFilter hfil
  set X' := (1 / 2 : ℚ) • (siteMatrix col).map (Int.cast : ℤ → ℚ) with hX'
  have hy : JacobiSeries.expStruts ℚ (X'.submatrix (frameArc g m).symm (frameArc g m).symm) ∈
      topSubstantial ℚ g (g + m) :=
    expStruts_mem_topSubstantial _ fun x y => by
      simp [X', frameArc, siteMatrix]
  have hRval : (zR - ⟨_, hy⟩ : TsA ℚ g (g + m)).1 ∈ JacobiSeries.iFilter ℚ _ 1 :=
    hlin hw hx R _ zR (hlinkR R hR) hzR
  have key := comp_tensor_id_sub_mem_iFilter hδ hd hRval
  rw [he] at key
  have hzero : lowestTerm ω k (TsA.id ℚ g).1 = 0 := by
    rw [lowestTerm_apply, component_transport_id ω k, if_neg (by omega)]
  have hkey : ∀ s ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) (k + 1), lowestTerm ω k s = 0 :=
    fun s hs => by
      rw [lowestTerm, LinearMap.comp_apply, LinearMap.comp_apply,
        JacobiSeries.iDegreePart_eq_zero (Nat.lt_succ_self k) hs, map_zero, map_zero]
  have hδs : leavesSeries δ = (-1 : ℚ) ^ k • slotSeries m k (infinitesimalClass ℚ k c) := by
    refine GradedCompletion.ext fun n => ?_
    rw [leavesSeries, JacobiSeries.recolour, GradedCompletion.component_map, map_smul,
      component_slotSeries]
    simp only [δ, hparts]
    split_ifs with h
    · rw [map_smul, DiagramSpace.recolour_recolour_apply,
        DiagramSpace.degreeProj_eq_self]
      · rfl
      · refine DiagramSpace.recolour_mem_degreePart _ _ _ ?_
        rw [← component_strandsValue_eq_chordMap hA k c hc, ← keep_ofOpenSpace_canonicalLift]
        exact DiagramSpace.keep_mem_degreePart _ _ _ (component_ofOpenSeries
          (canonicalLift ((strandsValue hA m c : CompletedChordAlgebra ℚ (Fin m)) - 1)) (k + 1) ▸
          GradedCompletion.component_mem (k + 1) _)
    · rw [map_zero, smul_zero]
  have h0 := hkey _ key
  rw [map_sub, map_sub, hzero, sub_zero, sub_eq_zero,
    comp_tensor_id_expStruts δ X' hy, hδs] at h0
  rw [← lowestTerm_apply, h0, frameTerm]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul]
  rfl

/-- **The lowest term of the value of a cut** is its graph. -/
theorem apply_cutValue {W : Type*} [AddCommGroup W] [Module ℚ W] {k n : ℕ} [NeZero k]
    (hn : n = k + 2)
    (φ : (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] W)
    (e : W →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g))
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (hform : ∀ col, IsFramePlaces col → ∀ c ∈ pureLCS n k,
      e (φ col (infinitesimalClass ℚ k c)) =
        (-1 : ℚ) ^ k • frameTerm ω k col (infinitesimalClass ℚ k c))
    {L : Type} [Fintype L] {G : Jacobi.Diagram (Fin k) L} (col : L → Fin g ⊕ Fin g)
    (hs : DiagramSpace.IsSubstantial Set.univ G col) {y : W}
    (hy : CutTree.IsCutValue φ LeafSite.colour (fun a => .pair a true) G col y) {r : ℕ}
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g) r) :
    e y = lowestTerm ω k (GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩) := by
  classical
  obtain ⟨C, _, D, eD, l, hc, hD, hcut, rfl⟩ := hy
  have hG : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s := fun l => by
    rcases hl : G.pair (Sum.inr l) with s | l'
    · exact ⟨s, rfl⟩
    · exact absurd ⟨trivial, trivial⟩ (hs l l' hl)
  set pl := CutTree.cutPlaces (P := LeafSite g n) LeafSite.colour (fun a => .pair a true) col eD
    with hpl
  have hplaces : IsFramePlaces pl := isFramePlaces_cutPlaces col eD
  set x := ChordRoot.fromRoot (genFamily ℚ) (eD l) (D.word ℚ eD (Sum.inr l)) with hx
  -- the tree as a diagram on its legs
  let T : TangleDiagram (Fin n) :=
    { V := Fin k
      L := L ⊕ C × Bool
      graph := D
      legs := fun s => [eD.symm s]
      legs_nodup := fun s => List.nodup_singleton _
      legs_disjoint := fun s t hst => by simpa [eq_comm] using hst
      legs_cover := fun l => ⟨eD l, by simp⟩
      linked_leg := fun v => ⟨l, hc.2 _ _⟩ }
  have hsite : T.site = eD := funext fun m => T.site_eq_of_mem (by simp [T])
  have htree : openVertexPart (Fin n) k (chordMap n x) =
      (-1 : ℚ) ^ k • DiagramSpace.of ℚ D eD := by
    have h := openVertexPart_chordMap_fromRoot T ⟨hc, hD⟩ (hsite ▸ eD.injective) l
    rw [show Fintype.card T.V = k from Fintype.card_fin k, hsite] at h
    exact h
  have hmem : x ∈ gradedPart ℚ n (k + 1) := by
    simpa using ChordRoot.fromRoot_word_mem_gradedPart (R := ℚ) hc hD eD.injective l
  have hlin : e (φ pl x) = (-1 : ℚ) ^ k • frameTerm ω k pl x := by
    rw [← span_infinitesimalClass_eq ℚ n k] at hmem
    refine LinearMap.eqOn_span (f := e ∘ₗ φ pl) (g := (-1 : ℚ) ^ k • frameTerm ω k pl)
      ?_ hmem
    rintro _ ⟨c, hc, rfl⟩
    exact hform pl hplaces c hc
  set D' := D.map (Equiv.sumCongr (Equiv.refl (Fin k × Fin 3)) eD) with hD'
  have hdeg : DiagramSpace.of ℚ D' (Sum.inr : Fin n → Empty ⊕ Fin n) ∈
      DiagramSpace.degreePart ℚ _ (k + 1) :=
    DiagramSpace.of_mem_degreePart _ _ (by simp only [Fintype.card_fin]; omega)
  have hslot : slotSeries n k x =
      (-1 : ℚ) ^ k • GradedCompletion.ofHomogeneous _ (k + 1) ⟨_, hdeg⟩ := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_slotSeries, map_smul, GradedCompletion.component_ofHomogeneous, htree]
    split_ifs
    · rw [map_smul, map_smul, DiagramSpace.recolour_of, show DiagramSpace.of ℚ D (Sum.inr ∘ eD) =
        DiagramSpace.of ℚ D' (Sum.inr : Fin n → Empty ⊕ Fin n) from
        (DiagramSpace.of_map D (Equiv.refl (Fin k)) eD _ _ fun _ => rfl).symm.trans (by
          rw [hD']
          congr 2),
        DiagramSpace.degreeProj_eq_self hdeg]
    · rw [smul_zero]
  show e (φ pl x) = _
  rw [hlin, frameTerm]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hslot, map_smul, smul_smul]
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, pairing_cut col hG hc hcut eD hdeg hr,
    JacobiSeries.recolour_recolour_apply, Sum.elim_comp_inl, JacobiSeries.recolour_id_apply,
    lowestTerm_apply, lowestTerm_apply, ← Series.chiInverseSPhi_yPart ω _ _
      (JacobiSeries.expStruts ℚ _ * _), JacobiSeries.yPart_expStruts_mul,
    Series.chiInverseSPhi_yPart]

/-- **The values of cuts in rational classes of forms**: they lie among the classes, and their
lowest terms are the graphs. -/
theorem cutValue_spec (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (hlink : ReadsLinking Φ)
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
    (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1)
    {T : CongruenceFiltration (Cylinder g)} (k : ℕ+) {n : ℕ} (hn : n = k + 2)
    (hlinkR : ∀ (col : Fin n → LeafSite g n) R, IsFrame col R → R.HasLinking (frameLinking col))
    (htriv : ∀ (col : Fin n → LeafSite g n) R X₁, IsFrame col R →
      IsSlotCap (1 : BraidGroup n) X₁ → (withCap R X₁).1 = (idClass g).1)
    (φ : (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] RationalAssociatedGraded T)
    (hφ : ∀ col, IsFramePlaces col → ∀ c ∈ pureLCS n k, ∃ (u : Cylinder g) (hu : T.rel k u 1),
      IsFrameForm col (c : BraidGroup n) u ∧
        φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} (hω : IsIntersectionForm ω)
    {Z : Cylinder g → Series (RationalHomology g)} (hZ : ∀ x, ∃ u, IsYValue Φ x u ∧
      Z x = Series.chiInverseSPhi ω rationalMeridian rationalParallel u)
    {L : Type} [Fintype L] {G : Jacobi.Diagram (Fin k) L} {col : L → Fin g ⊕ Fin g}
    (hs : DiagramSpace.IsSubstantial Set.univ G col) {y : RationalAssociatedGraded T}
    (hy : CutTree.IsCutValue φ LeafSite.colour (fun a => .pair a true) G col y) :
    y ∈ Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} ∧
      ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
        (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) →
        ∀ (r : ℕ) (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r),
          e y = (Series.chiInverseSPhi ω rationalMeridian rationalParallel
            (GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩)).component k := by
  have : NeZero (k : ℕ) := ⟨k.pos.ne'⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨?_, fun e he r hr => ?_⟩
  · obtain ⟨C, _, D, eD, l, hc, hD, -, rfl⟩ := hy
    have hmem : ChordRoot.fromRoot (genFamily ℚ) (eD l) (D.word ℚ eD (Sum.inr l)) ∈
        gradedPart ℚ n ((k : ℕ) + 1) := by
      simpa using ChordRoot.fromRoot_word_mem_gradedPart (R := ℚ) hc hD eD.injective l
    rw [← span_infinitesimalClass_eq ℚ n k] at hmem
    rw [← Submodule.mem_comap]
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨c, hc', rfl⟩
    obtain ⟨u, hu, -, hφu⟩ := hφ _ (isFramePlaces_cutPlaces col eD) c hc'
    rw [SetLike.mem_coe, Submodule.mem_comap, hφu]
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  · rw [← lowestTerm_apply]
    refine apply_cutValue hn φ e (fun pl hpl c hc => ?_) col hs hy hr
    obtain ⟨u, hu, hform, hφu⟩ := hφ pl hpl c hc
    obtain ⟨z, hz, hZu⟩ := (exists_isYValue_iff ω Φ u _).1 (hZ u)
    rw [hφu, he, hZu,
      component_value_frameForm hA hΦ hlink hex huniq hid hcomp hlin (hlinkR pl) (htriv pl)
        k.pos hc hform hω hz]

end FiniteTypeFoundations.CylinderLie

end
