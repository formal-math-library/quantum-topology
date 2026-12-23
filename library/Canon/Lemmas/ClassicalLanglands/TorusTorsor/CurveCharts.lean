import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.LocallyTrivial
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Torsors of a split torus on a curve

A torsor of a split torus on a smooth projective connected curve has a section on an affine open
through any given finitely many closed points: a local section near one more point is moved to
agree with a given one by a rational point of the torus with the required orders. Hence it has
sections on two affine charts.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_isAffineOpen_section`: an affine open through given points.
* `AlgebraicGeometry.SplitTorus.exists_twoCharts`: two affine charts with sections.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace ClassicalLanglands.CurveBridge

open CurveField AlgebraicGeometry AlgebraicSet

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f]

include f

/-- A non-zero rational function of order zero at every closed point of an open set is a unit
section over it. -/
theorem exists_unit_germ_eq {U : X.Opens} [Nonempty U] {z : X.functionField} (hz : z ≠ 0)
    (h : letI := functionFieldAlgebra f
      ∀ x : closedPoints X, x.1 ∈ U → ord (toPlace f x) z = 0) :
    ∃ v : Γ(X, U)ˣ, X.germToFunctionField U v = z := by
  let _ := functionFieldAlgebra f
  have hsec (w : X.functionField) (hw : ∀ x : closedPoints X, x.1 ∈ U → 0 ≤ ord (toPlace f x) w) :
      ∃ s : Γ(X, U), X.germToFunctionField U s = w := by
    refine exists_germToFunctionField_eq w fun x hx => ?_
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact ⟨w, congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) w)
        (X.presheaf.stalkSpecializes_refl (genericPoint X))⟩
    · exact (mem_toPlace_ring_iff f ⟨x, hcl⟩ w).1 (mem_ring_of_ord_nonneg _ (hw ⟨x, hcl⟩ hx))
  obtain ⟨s, hs⟩ := hsec z fun x hx => (h x hx).ge
  obtain ⟨s', hs'⟩ := hsec z⁻¹ fun x hx => by rw [ord_inv, h x hx, neg_zero]
  exact ⟨Units.mkOfMulEqOne s s' (X.germToFunctionField_injective U (by
    rw [map_mul, map_one, hs, hs', mul_inv_cancel₀ hz])), hs⟩

/-- A non-zero rational function with prescribed orders at finitely many closed points. -/
theorem exists_ord_eq (s : Finset (closedPoints X)) (n : closedPoints X → ℤ) :
    letI := functionFieldAlgebra f
    ∃ z : X.functionField, z ≠ 0 ∧ ∀ x ∈ s, ord (toPlace f x) z = n x := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  choose π hπ0 hπ using fun x : closedPoints X => exists_ord_eq_one (toPlace f x)
  let a : closedPoints X → X.functionField := fun x => π x ^ n x
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ s, ∀ y ∈ s, |ord (toPlace f y) (a x)| + |n y| < N :=
    ⟨(∑ x ∈ s, ∑ y ∈ s, ((ord (toPlace f y) (a x)).natAbs + (n y).natAbs)) + 1, fun x hx y hy => by
      have h1 := Finset.single_le_sum
        (f := fun y => (ord (toPlace f y) (a x)).natAbs + (n y).natAbs)
        (fun _ _ => Nat.zero_le _) hy
      have h2 := Finset.single_le_sum
        (f := fun x => ∑ y ∈ s, ((ord (toPlace f y) (a x)).natAbs + (n y).natAbs))
        (fun _ _ => Nat.zero_le _) hx
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega⟩
  by_cases hs : s.Nonempty
  swap
  · exact ⟨1, one_ne_zero, fun x hx => absurd ⟨x, hx⟩ hs⟩
  have hsub (x : closedPoints X) :
      toPlace f x ∉ (s.erase x).image (toPlace f) := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun y hy h => (Finset.ne_of_mem_erase hy) (toPlace_injective f h)
  choose e he he' using fun x : closedPoints X =>
    exists_near_one (toPlace f x) ((s.erase x).image (toPlace f)) (hsub x) (2 * N)
  let z := ∑ x ∈ s, a x * e x
  have key : ∀ y ∈ s, z - a y = 0 ∨ n y < ord (toPlace f y) (z - a y) := by
    intro y hy
    have hmem (b : X.functionField) (hb : b ≠ 0) (c : X.functionField)
        (hc : c = 0 ∨ ((2 * N : ℕ) : ℤ) ≤ ord (toPlace f y) c)
        (hbN : |ord (toPlace f y) b| + |n y| < N) :
        b * c = 0 ∨ n y < ord (toPlace f y) (b * c) := by
      refine hc.imp (fun h => by rw [h, mul_zero]) fun h => ?_
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [CurveField.ord_zero] at h
        have := abs_nonneg (ord (toPlace f y) b)
        have := abs_nonneg (n y)
        omega
      rw [ord_mul _ hb hc0]
      have := neg_abs_le (ord (toPlace f y) b)
      have := le_abs_self (n y)
      omega
    have hne : ∀ x, a x ≠ 0 := fun x => zpow_ne_zero _ (hπ0 x)
    have hsplit : z - a y = a y * (e y - 1) + ∑ x ∈ s.erase y, a x * e x := by
      simp only [z]
      rw [← Finset.add_sum_erase s _ hy]
      ring
    rw [hsplit]
    have hall : ∀ t ∈ ({a y * (e y - 1)} : Multiset X.functionField) +
        ((s.erase y).val.map fun x => a x * e x),
        t = 0 ∨ n y < ord (toPlace f y) t := by
      intro t ht
      rcases Multiset.mem_add.1 ht with ht | ht
      · rw [Multiset.mem_singleton.1 ht]
        exact hmem _ (hne y) _ (he y) (hN y hy y hy)
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ht
        have hx' : x ≠ y ∧ x ∈ s := Finset.mem_erase.1 hx
        exact hmem _ (hne x) _ (he' x (toPlace f y) (Finset.mem_image_of_mem _
          (Finset.mem_erase.2 ⟨hx'.1.symm, hy⟩))) (hN x hx'.2 y hy)
    have hsum : a y * (e y - 1) + ∑ x ∈ s.erase y, a x * e x =
        (({a y * (e y - 1)} : Multiset X.functionField) +
          ((s.erase y).val.map fun x => a x * e x)).sum := by
      simp [Finset.sum]
    rw [hsum]
    revert hall
    induction (({a y * (e y - 1)} : Multiset X.functionField) +
        ((s.erase y).val.map fun x => a x * e x)) using Multiset.induction_on with
    | empty => simp
    | cons t m ih =>
      intro hall
      rw [Multiset.sum_cons]
      have h1 := hall t (Multiset.mem_cons_self _ _)
      have h2 := ih fun u hu => hall u (Multiset.mem_cons_of_mem hu)
      by_cases h0 : t + m.sum = 0
      · exact Or.inl h0
      rcases h1 with h1 | h1
      · simpa [h1] using h2
      rcases h2 with h2 | h2
      · exact Or.inr (by rwa [h2, add_zero])
      exact Or.inr (lt_of_lt_of_le (lt_min h1 h2) (le_ord_add _ h0))
  have hord : ∀ y ∈ s, z ≠ 0 ∧ ord (toPlace f y) z = n y := by
    intro y hy
    have ha : ord (toPlace f y) (a y) = n y := by rw [ord_zpow, hπ, mul_one]
    rcases key y hy with h | h
    · rw [sub_eq_zero.1 h]; exact ⟨zpow_ne_zero _ (hπ0 y), ha⟩
    by_cases hd : z - a y = 0
    · rw [sub_eq_zero.1 hd]; exact ⟨zpow_ne_zero _ (hπ0 y), ha⟩
    have := ord_add_eq_of_lt (toPlace f y) (zpow_ne_zero _ (hπ0 y)) hd (by rwa [ha])
    rwa [add_sub_cancel, ha] at this
  exact ⟨z, (hord _ hs.choose_spec).1, fun y hy => (hord y hy).2⟩

/-- The closed points where finitely many rational functions all have order zero are those of a
non-empty open set. -/
theorem exists_opens_ord_eq_zero {J : Type*} [Finite J] (z : J → X.functionField) :
    letI := functionFieldAlgebra f
    ∃ A : X.Opens, genericPoint X ∈ A ∧
      ∀ y : closedPoints X, y.1 ∈ A ↔ ∀ i, ord (toPlace f y) (z i) = 0 := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let bad : Set (closedPoints X) := ⋃ i, {y | ord (toPlace f y) (z i) ≠ 0}
  have hfin : bad.Finite := Set.finite_iUnion fun i =>
    (finite_setOf_ord_ne_zero (z i)).preimage (toPlace_injective f).injOn
  have hcl : IsClosed (Subtype.val '' bad : Set X) := by
    rw [← Set.biUnion_of_singleton (Subtype.val '' bad : Set X)]
    exact (hfin.image _).isClosed_biUnion fun y hy => by
      obtain ⟨y, -, rfl⟩ := hy
      exact y.2
  refine ⟨⟨_, hcl.isOpen_compl⟩, ?_, fun y => ?_⟩
  · rintro ⟨y, hy, hyg⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    obtain ⟨x, hx⟩ := exists_isClosed_singleton f
    have hg : IsClosed ({genericPoint X} : Set X) := hyg ▸ y.2
    have := isDiscreteValuationRing_stalk f hx
    have hxg : x ∈ closure ({genericPoint X} : Set X) := by
      rw [(genericPoint_spec X).def]; trivial
    rw [hg.closure_eq] at hxg
    obtain rfl : x = genericPoint X := hxg
    exact IsDiscreteValuationRing.not_isField (X.presheaf.stalk (genericPoint X))
      (Field.toIsField X.functionField)
  · change y.1 ∉ Subtype.val '' bad ↔ _
    simp [bad, Subtype.val_injective.mem_set_image]

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.SplitTorus

open ClassicalLanglands CurveBridge CurveField AlgebraicSet

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

/-- The spectrum of the sections over an open set, over `k` through the constants. -/
abbrev chartSpec (U : C.left.Opens) : Over (Spec (CommRingCat.of k)) :=
  letI := (constants C.hom U).toAlgebra
  spec k Γ(C.left, U)

/-- Restriction of charts. -/
abbrev chartRes {U V : C.left.Opens} (h : V ≤ U) : chartSpec V ⟶ chartSpec U :=
  letI := (constants C.hom U).toAlgebra
  letI := (constants C.hom V).toAlgebra
  specMap k
    ({ (C.left.presheaf.map (homOfLE h).op).hom with
        commutes' := map_constants C.hom h } : Γ(C.left, U) →ₐ[k] Γ(C.left, V))

/-- The inclusion of an affine chart. -/
def chartι {U : C.left.Opens} (hU : IsAffineOpen U) : chartSpec U ⟶ C :=
  Over.homMk hU.fromSpec (by
    have e := IsAffineOpen.SpecMap_appLE_fromSpec C.hom (isAffineOpen_top _) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at e
    exact e.symm)

/-- Restriction commutes with the inclusions. -/
@[reassoc]
theorem chartRes_chartι {U V : C.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : chartRes h ≫ chartι hU = chartι hV :=
  Over.OverMorphism.ext (hU.map_fromSpec hV (homOfLE h).op)

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {P : Over (Spec (CommRingCat.of k))} [RightActObj (scheme k M) P] {π : P ⟶ C}

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Two sections on affine charts which agree on the intersection glue. -/
theorem exists_section_sup {U V : C.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : IsAffineOpen (U ⊓ V)) (s : chartSpec U ⟶ P) (t : chartSpec V ⟶ P)
    (hs : s ≫ π = chartι hU) (ht : t ≫ π = chartι hV)
    (h : chartRes (inf_le_left : U ⊓ V ≤ U) ≫ s = chartRes (inf_le_right : U ⊓ V ≤ V) ≫ t) :
    ∃ r : openOver (U ⊔ V) ⟶ P, r ≫ π = openι (U ⊔ V) := by
  let 𝒰 : (U ⊔ V : C.left.Opens).toScheme.OpenCover :=
    { I₀ := Bool
      X := fun b => ((bif b then U else V : C.left.Opens) : Scheme)
      f := fun b => C.left.homOfLE (by cases b; exacts [le_sup_right, le_sup_left])
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, inferInstance⟩
        rcases x.2 with hx | hx
        · exact ⟨true, ⟨⟨x.1, hx⟩, Subtype.ext (congrArg (fun m => m ⟨x.1, hx⟩)
            (C.left.homOfLE_ι (le_sup_left : U ≤ U ⊔ V)) :)⟩⟩
        · exact ⟨false, ⟨⟨x.1, hx⟩, Subtype.ext (congrArg (fun m => m ⟨x.1, hx⟩)
            (C.left.homOfLE_ι (le_sup_right : V ≤ U ⊔ V)) :)⟩⟩ }
  let g : ∀ b, 𝒰.X b ⟶ P.left
    | true => hU.isoSpec.hom ≫ s.left
    | false => hV.isoSpec.hom ≫ t.left
  have hres {W : C.left.Opens} (hW : IsAffineOpen W) (hle : U ⊓ V ≤ W) (a : chartSpec W ⟶ P) :
      hUV.isoSpec.inv ≫ C.left.homOfLE hle ≫ hW.isoSpec.hom ≫ a.left =
        (chartRes hle ≫ a).left := by
    change _ = Spec.map (C.left.presheaf.map (homOfLE hle).op) ≫ a.left
    have e : hUV.isoSpec.inv ≫ C.left.homOfLE hle ≫ hW.isoSpec.hom =
        Spec.map (C.left.presheaf.map (homOfLE hle).op) := by
      rw [← Category.assoc, ← Iso.eq_comp_inv, ← cancel_mono W.ι, Category.assoc, Category.assoc,
        Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι]
      exact (hW.map_fromSpec hUV (homOfLE hle).op).symm
    exact ((congrArg (hUV.isoSpec.inv ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ a.left) e)
  have key : C.left.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ g true =
      C.left.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ g false := by
    rw [← cancel_epi hUV.isoSpec.inv]
    exact (hres hU inf_le_left s).trans ((congrArg CommaMorphism.left h).trans
      (hres hV inf_le_right t).symm)
  have hg : ∀ a b, pullback.fst (𝒰.f a) (𝒰.f b) ≫ g a = pullback.snd _ _ ≫ g b := by
    have hbase := isPullback_opens_inf_le (le_sup_left : U ≤ U ⊔ V) (le_sup_right : V ≤ U ⊔ V)
    intro a b
    cases a <;> cases b
    · rw [(cancel_mono (𝒰.f false)).1 pullback.condition]
    · have h1 := hbase.flip.isoPullback_hom_fst
      have h2 := hbase.flip.isoPullback_hom_snd
      rw [← cancel_epi hbase.flip.isoPullback.hom]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g false) h1).trans
        (key.symm.trans ((congrArg (· ≫ g true) h2).symm.trans (Category.assoc _ _ _))))
    · have h1 := hbase.isoPullback_hom_fst
      have h2 := hbase.isoPullback_hom_snd
      rw [← cancel_epi hbase.isoPullback.hom]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g true) h1).trans
        (key.trans ((congrArg (· ≫ g false) h2).symm.trans (Category.assoc _ _ _))))
    · rw [(cancel_mono (𝒰.f true)).1 pullback.condition]
  have hproj : 𝒰.glueMorphisms g hg ≫ π.left = (U ⊔ V).ι := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun b => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    cases b
    · have e : hV.isoSpec.hom ≫ hV.fromSpec = V.ι := by
        rw [← hV.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (hV.isoSpec.hom ≫ ·)
        (congrArg CommaMorphism.left ht))).trans e).trans
          (C.left.homOfLE_ι (le_sup_right : V ≤ U ⊔ V)).symm
    · have e : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
        rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (hU.isoSpec.hom ≫ ·)
        (congrArg CommaMorphism.left hs))).trans e).trans
          (C.left.homOfLE_ι (le_sup_left : U ≤ U ⊔ V)).symm
  refine ⟨Over.homMk (𝒰.glueMorphisms g hg) ?_, Over.OverMorphism.ext hproj⟩
  rw [← Over.w π, reassoc_of% hproj]
  rfl

/-- A section on an open set restricts to the affine charts inside it. -/
theorem exists_chart_section {W U : C.left.Opens} (r : openOver W ⟶ P) (hr : r ≫ π = openι W)
    (hU : IsAffineOpen U) (h : U ≤ W) : ∃ s : chartSpec U ⟶ P, s ≫ π = chartι hU := by
  let j : chartSpec U ⟶ openOver W := Over.homMk (hU.isoSpec.inv ≫ C.left.homOfLE h) (by
    change (hU.isoSpec.inv ≫ C.left.homOfLE h) ≫ W.ι ≫ C.hom = _
    rw [Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc]
    exact Over.w (chartι hU))
  refine ⟨j ≫ r, ?_⟩
  rw [Category.assoc, hr]
  exact Over.OverMorphism.ext (show (hU.isoSpec.inv ≫ C.left.homOfLE h) ≫ W.ι = hU.fromSpec by
    rw [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι])

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

/-- **A torsor of a split torus on a curve has a section on an affine open through any finitely
many closed points.** -/
theorem exists_isAffineOpen_section [IsIntegral C.left] [Flat π.left] [Surjective π.left]
    [LocallyOfFinitePresentation π.left]
    (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
    (S : Finset (closedPoints C.left)) :
    ∃ (U : C.left.Opens) (hU : IsAffineOpen U) (s : chartSpec U ⟶ P),
      s ≫ π = chartι hU ∧ Nonempty U ∧ ∀ x ∈ S, x.1 ∈ U := by
  classical
  let _ := functionFieldAlgebra C.hom
  have := isCurveField C.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) C.hom
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : C.left.IsSeparated := ⟨by rw [← terminal.comp_from C.hom]; infer_instance⟩
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨W, hW, r, hr⟩ := exists_section_nhds π hP (genericPoint C.left)
    have : Nonempty W := ⟨⟨_, hW⟩⟩
    obtain ⟨U, hU, hUW, -, hne⟩ := exists_isAffineOpen_le C.hom W ∅ Set.finite_empty
      (by simp) (Set.empty_subset _)
    obtain ⟨s, hs⟩ := exists_chart_section r hr hU hUW
    exact ⟨U, hU, s, hs, hne, by simp⟩
  | insert x S hxS ih =>
    obtain ⟨U, hU, s, hs, hUne, hSU⟩ := ih
    by_cases hxU : x.1 ∈ U
    · exact ⟨U, hU, s, hs, hUne, fun y hy => (Finset.mem_insert.1 hy).elim (· ▸ hxU) (hSU y)⟩
    obtain ⟨W, hxW, r, hr⟩ := exists_section_nhds π hP x.1
    let S₀ : Set C.left := Subtype.val '' (S : Set (closedPoints C.left))
    have hS₀cl : IsClosed S₀ := by
      rw [← Set.biUnion_of_singleton S₀]
      exact (S.finite_toSet.image _).isClosed_biUnion fun y hy => by
        obtain ⟨z, -, rfl⟩ := hy
        exact z.2
    let W' : C.left.Opens := W ⊓ ⟨S₀ᶜ, hS₀cl.isOpen_compl⟩
    have hxW' : x.1 ∈ W' := ⟨hxW, by
      rintro ⟨y, hy, hyx⟩
      exact hxS (Subtype.ext hyx ▸ hy)⟩
    have : Nonempty W' := ⟨⟨_, hxW'⟩⟩
    obtain ⟨V, hV, hVW, hxV, hVne⟩ := exists_isAffineOpen_le C.hom W' {x.1} (Set.finite_singleton _)
      (fun y hy => Set.mem_singleton_iff.1 hy ▸ x.2) (Set.singleton_subset_iff.2 hxW')
    obtain ⟨t, ht⟩ := exists_chart_section r hr hV (hVW.trans inf_le_left)
    -- the rational point between the two sections
    have hI := hU.inf hV
    have : Nonempty ↑(U ⊓ V) :=
      ⟨⟨genericPoint C.left, ((genericPoint_spec C.left).mem_open_set_iff U.2).2
        (by simpa using hUne.elim fun w => ⟨w.1, w.2⟩),
        ((genericPoint_spec C.left).mem_open_set_iff V.2).2
          (by simpa using hVne.elim fun w => ⟨w.1, w.2⟩)⟩⟩
    let _ := (constants C.hom (U ⊓ V)).toAlgebra
    obtain ⟨τ, hτ, -⟩ := RightActObj.existsUnique_translation hP
      (chartRes (inf_le_left : U ⊓ V ≤ U) ≫ s) (chartRes (inf_le_right : U ⊓ V ≤ V) ≫ t) (by
        rw [Category.assoc, Category.assoc, hs, ht, chartRes_chartι hU hI, chartRes_chartι hV hI])
    let χ := (pointsEquiv k _).symm τ
    let b := Module.Free.chooseBasis ℤ M
    let w : Module.Free.ChooseBasisIndex ℤ M → C.left.functionField := fun i =>
      C.left.germToFunctionField (U ⊓ V) (χ (Multiplicative.ofAdd (b i)) : Γ(C.left, U ⊓ V))
    choose z hz0 hz using fun i => exists_ord_eq C.hom (insert x S)
      (fun y => if y = x then ord (toPlace C.hom x) (w i) else 0)
    have hw0 : ∀ i, w i ≠ 0 := fun i => (map_ne_zero_iff _
      (C.left.germToFunctionField_injective _)).2 (Units.ne_zero _)
    obtain ⟨A, hA⟩ := exists_opens_ord_eq_zero C.hom z
    obtain ⟨B, hB⟩ := exists_opens_ord_eq_zero C.hom fun i => z i / w i
    have hgen (O : C.left.Opens) (hne : Nonempty O) : genericPoint C.left ∈ O :=
      ((genericPoint_spec C.left).mem_open_set_iff O.2).2
        (by simpa using hne.elim fun w => ⟨w.1, w.2⟩)
    have : Nonempty ↑(U ⊓ A) := ⟨⟨_, hgen U hUne, hA.1⟩⟩
    have : Nonempty ↑(V ⊓ B) := ⟨⟨_, hgen V hVne, hB.1⟩⟩
    obtain ⟨U', hU', hU'le, hSU', hU'ne⟩ := exists_isAffineOpen_le C.hom (U ⊓ A) S₀
      (S.finite_toSet.image _) (by rintro _ ⟨y, -, rfl⟩; exact y.2) (by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨hSU y hy, (hA.2 y).2 fun i => ?_⟩
        rw [hz i y (Finset.mem_insert_of_mem hy), if_neg fun h => hxS (by rw [← h]; exact hy)])
    obtain ⟨V', hV', hV'le, hxV', hV'ne⟩ := exists_isAffineOpen_le C.hom (V ⊓ B) {x.1}
      (Set.finite_singleton _) (fun y hy => Set.mem_singleton_iff.1 hy ▸ x.2) (by
        rw [Set.singleton_subset_iff]
        refine ⟨hxV rfl, (hB.2 x).2 fun i => ?_⟩
        rw [div_eq_mul_inv, ord_mul _ (hz0 i) (inv_ne_zero (hw0 i)), ord_inv,
          hz i x (Finset.mem_insert_self x S), if_pos rfl, add_neg_cancel])
    choose v hv using fun i => exists_unit_germ_eq C.hom (U := U') (hz0 i)
      fun y hy => (hA.2 y).1 (hU'le hy).2 i
    choose u hu using fun i => exists_unit_germ_eq C.hom (U := V')
      (div_ne_zero (hz0 i) (hw0 i)) fun y hy => (hB.2 y).1 (hV'le hy).2 i
    let _ := (constants C.hom U').toAlgebra
    let _ := (constants C.hom V').toAlgebra
    let point {R : Type u} [CommRing R] (a : Module.Free.ChooseBasisIndex ℤ M → Rˣ) :
        Multiplicative M →* Rˣ :=
      AddMonoidHom.toMultiplicativeLeft
        (b.constr ℤ fun i => Additive.ofMul (a i)).toAddMonoidHom
    let α := pointsEquiv k (Γ(C.left, U')) (point v)
    let β := pointsEquiv k (Γ(C.left, V')) (point u)
    let s' := lift (chartRes (hU'le.trans inf_le_left) ≫ s) α ≫ RightActObj.act
    let t' := lift (chartRes (hV'le.trans inf_le_left) ≫ t) β ≫ RightActObj.act
    have hs' : s' ≫ π = chartι hU' := by
      simp only [s', Category.assoc, hP.w, lift_fst_assoc, hs, chartRes_chartι hU hU']
    have ht' : t' ≫ π = chartι hV' := by
      simp only [t', Category.assoc, hP.w, lift_fst_assoc, ht, chartRes_chartι hV hV']
    have hI' := hU'.inf hV'
    have hle : U' ⊓ V' ≤ U ⊓ V := inf_le_inf (hU'le.trans inf_le_left) (hV'le.trans inf_le_left)
    have : Nonempty ↑(U' ⊓ V') := ⟨⟨_, hgen U' hU'ne, hgen V' hV'ne⟩⟩
    let _ := (constants C.hom (U' ⊓ V')).toAlgebra
    have htr : chartRes (inf_le_left : U' ⊓ V' ≤ U') ≫ α =
        (chartRes hle ≫ τ) * (chartRes (inf_le_right : U' ⊓ V' ≤ V') ≫ β) := by
      have hτχ : τ = pointsEquiv k _ χ := ((pointsEquiv k _).apply_symm_apply τ).symm
      rw [hτχ]
      simp only [α, β, chartRes, pointsEquiv_comp]
      rw [← map_mul]
      congr 1
      refine AddMonoidHom.toMultiplicativeLeft.symm.injective ?_
      refine AddMonoidHom.toIntLinearMap_injective (b.ext fun i => ?_)
      refine Additive.toMul.injective (Units.ext ?_)
      change C.left.presheaf.map (homOfLE _).op _ =
        C.left.presheaf.map (homOfLE _).op _ * C.left.presheaf.map (homOfLE _).op _
      apply C.left.germToFunctionField_injective (U' ⊓ V')
      rw [map_mul]
      have hres {O O' : C.left.Opens} [Nonempty O] [Nonempty O'] (h : O' ≤ O) (a : Γ(C.left, O)) :
          C.left.germToFunctionField O' (C.left.presheaf.map (homOfLE h).op a) =
            C.left.germToFunctionField O a :=
        C.left.presheaf.germ_res_apply (homOfLE h) _ _ a
      simp only [hres]
      simp [point, hu, hv, w, mul_div_cancel₀ _ (hw0 i)]
    obtain ⟨r', hr'⟩ := exists_section_sup hU' hV' hI' s' t' hs' ht' (by
      simp only [s', t', comp_lift_assoc]
      rw [htr, RightActObj.act_mul]
      congr 2
      have e₁ {O O' O'' : C.left.Opens} (h₁ : O' ≤ O) (h₂ : O'' ≤ O') :
          chartRes h₂ ≫ chartRes h₁ = chartRes (h₂.trans h₁) := by
        refine Over.OverMorphism.ext ?_
        change Spec.map (C.left.presheaf.map _) ≫ Spec.map (C.left.presheaf.map _) =
          Spec.map (C.left.presheaf.map _)
        rw [← Spec.map_comp, ← Functor.map_comp]
        rfl
      rw [← Category.assoc, e₁, ← Category.assoc, e₁]
      have hh := congrArg (chartRes hle ≫ ·) hτ
      simp only [← Category.assoc, e₁, comp_lift] at hh
      exact hh)
    have : Nonempty ↑(U' ⊔ V') := ⟨⟨_, Or.inl (hgen U' hU'ne)⟩⟩
    obtain ⟨O, hO, hOle, hSO, hOne⟩ := exists_isAffineOpen_le C.hom (U' ⊔ V') (insert x.1 S₀)
      ((S.finite_toSet.image _).insert _) (by
        rintro _ (rfl | ⟨y, -, rfl⟩)
        · exact x.2
        · exact y.2) (by
        rintro _ (rfl | hy)
        · exact Or.inr (hxV' rfl)
        · exact Or.inl (hSU' hy))
    obtain ⟨o, ho⟩ := exists_chart_section r' hr' hO hOle
    refine ⟨O, hO, o, ho, hOne, fun y hy => hSO ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩

/-- **A torsor of a split torus on a curve has sections on two affine charts.** -/
theorem exists_twoCharts [IsIntegral C.left] [Flat π.left] [Surjective π.left]
    [LocallyOfFinitePresentation π.left]
    (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π) :
    ∃ (U₀ U₁ : C.left.Opens) (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
      (s₀ : chartSpec U₀ ⟶ P) (s₁ : chartSpec U₁ ⟶ P), s₀ ≫ π = chartι h₀ ∧ s₁ ≫ π = chartι h₁ ∧
      U₀ ⊔ U₁ = ⊤ ∧ IsAffineOpen (U₀ ⊓ U₁) ∧ Nonempty ↑(U₀ ⊓ U₁) := by
  have : C.left.IsSeparated := ⟨by rw [← terminal.comp_from C.hom]; infer_instance⟩
  obtain ⟨U₀, h₀, s₀, hs₀, hne₀, -⟩ := exists_isAffineOpen_section hP ∅
  have hne : (U₀ : Set C.left).Nonempty := hne₀.elim fun w => ⟨w.1, w.2⟩
  have hfin : {y : closedPoints C.left | y.1 ∉ U₀}.Finite :=
    ((finite_compl_of_nonempty C.hom U₀ hne).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨trivial, hy⟩
  obtain ⟨U₁, h₁, s₁, hs₁, hne₁, hS⟩ := exists_isAffineOpen_section hP hfin.toFinset
  refine ⟨U₀, U₁, h₀, h₁, s₀, s₁, hs₀, hs₁, top_le_iff.1 fun y _ => ?_, h₀.inf h₁,
    ⟨⟨genericPoint C.left, ((genericPoint_spec C.left).mem_open_set_iff U₀.2).2 (by simpa using hne),
      ((genericPoint_spec C.left).mem_open_set_iff U₁.2).2
        (by simpa using hne₁.elim fun w => ⟨w.1, w.2⟩)⟩⟩⟩
  rcases eq_genericPoint_or_isClosed C.hom y with rfl | hcl
  · exact Or.inl (((genericPoint_spec C.left).mem_open_set_iff U₀.2).2 (by simpa using hne))
  · by_cases hy : y ∈ U₀
    · exact Or.inl hy
    · exact Or.inr (hS ⟨y, hcl⟩ (hfin.mem_toFinset.2 hy))

end AlgebraicGeometry.SplitTorus
