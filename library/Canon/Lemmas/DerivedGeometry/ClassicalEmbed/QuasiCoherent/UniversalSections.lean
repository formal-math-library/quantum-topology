import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Universal
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnMap

/-!
# Global sections of universal multilinear maps between affine schemes

Over affine schemes the target of a universal multilinear map of complexes of quasi-coherent
modules is generated, in each degree, by the values on tuples of global sections.  If the sources
have global bases with coordinate functions, the values on the tuples of basis elements are a
basis.

## Main results

* `Scheme.ComplexMultilinearMap.IsUniversal.span_values_eq_top`: generation;
* `Scheme.ComplexMultilinearMap.IsUniversal.bijective_linearCombination`: bases.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

open Modules

variable {X Y : Scheme.{u}}

namespace GradedSection

variable {K : CochainComplex X.Modules ℤ} {U V : X.Opens}

/-- Components commute with restriction. -/
theorem component_restrict (i : U ⟶ V) (x : GradedSection K V) (n : ℤ) :
    (x.restrict i).component n = (K.X n).presheaf.map i.op (x.component n) := by
  by_cases h : x.1 = n
  · subst h
    rw [component_self]
    exact component_self (x.restrict i)
  · rw [component_of_ne _ h, component_of_ne (x.restrict i) h, map_zero]

end GradedSection

namespace ComplexMultilinearMap

variable {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex X.Modules ℤ} {T : CochainComplex Y.Modules ℤ}
  {u : ComplexMultilinearMap f K T}

section Coordinates

variable (d : ι → ℤ) (c : ∀ a, (K a).X (d a) ⟶ structureModule X)

/-- The value of a coordinate function at a homogeneous section, along `f`. -/
def coordinateValue (a : ι) (U : X.Opens) (z : GradedSection (K a) U) : Γ(Y, f ⁻¹ᵁ U) :=
  f.app U (show Γ(X, U) from (c a).app U (z.component (d a)))

omit [Fintype ι] [LinearOrder ι] in
theorem coordinateValue_of_ne (a : ι) (U : X.Opens) (z : GradedSection (K a) U) (h : z.1 ≠ d a) :
    coordinateValue (f := f) d c a U z = 0 := by
  rw [coordinateValue, GradedSection.component_of_ne _ h]
  exact (congrArg (f.app U) (map_zero ((c a).app U).hom)).trans (map_zero _)

omit [Fintype ι] [LinearOrder ι] in
theorem coordinateValue_self (a : ι) (U : X.Opens) (v : Γ((K a).X (d a), U)) :
    coordinateValue (f := f) d c a U ⟨d a, v⟩ =
      f.app U (show Γ(X, U) from (c a).app U v) := by
  rw [coordinateValue, GradedSection.component_self ⟨d a, v⟩]

omit [Fintype ι] [LinearOrder ι] in
theorem coordinateValue_add (a : ι) (U : X.Opens) (m : ℤ) (v w : Γ((K a).X m, U)) :
    coordinateValue (f := f) d c a U ⟨m, v + w⟩ =
      coordinateValue d c a U ⟨m, v⟩ + coordinateValue d c a U ⟨m, w⟩ := by
  by_cases h : m = d a
  · subst h
    rw [coordinateValue_self, coordinateValue_self, coordinateValue_self]
    exact (congrArg (f.app U) (_root_.map_add ((c a).app U).hom v w)).trans
      (_root_.map_add (f.app U).hom _ _)
  · rw [coordinateValue_of_ne _ _ _ _ _ h, coordinateValue_of_ne _ _ _ _ _ h,
      coordinateValue_of_ne _ _ _ _ _ h, add_zero]

omit [Fintype ι] [LinearOrder ι] in
theorem coordinateValue_smul (a : ι) (U : X.Opens) (m : ℤ) (r : Γ(X, U)) (v : Γ((K a).X m, U)) :
    coordinateValue (f := f) d c a U ⟨m, r • v⟩ =
      f.app U r * coordinateValue d c a U ⟨m, v⟩ := by
  by_cases h : m = d a
  · subst h
    rw [coordinateValue_self, coordinateValue_self]
    exact (congrArg (f.app U) (Hom.app_smul (c a) r v)).trans (map_mul (f.app U).hom r _)
  · rw [coordinateValue_of_ne _ _ _ _ _ h, coordinateValue_of_ne _ _ _ _ _ h, mul_zero]

/-- The product of coordinate functions of the members of a tuple. -/
def coordinateProduct : DegreeMultilinearMap f K (structureModule Y) (∑ a, d a) where
  app U x := (show Γ(Y, f ⁻¹ᵁ U) from ∏ a, coordinateValue d c a U (x a))
  app_eq_zero U x h := by
    obtain ⟨a, ha⟩ : ∃ a, (x a).1 ≠ d a := by
      by_contra hc
      push Not at hc
      exact h (Finset.sum_congr rfl fun a _ => hc a)
    change (∏ b, coordinateValue d c b U (x b)) = (0 : Γ(Y, f ⁻¹ᵁ U))
    exact Finset.prod_eq_zero (Finset.mem_univ a) (coordinateValue_of_ne d c a U _ ha)
  map_add U x a m v w := by
    change (∏ b, coordinateValue d c b U _) =
      (∏ b, coordinateValue d c b U _) + ∏ b, coordinateValue d c b U _
    have hu : ∀ z : GradedSection (K a) U,
        (∏ b, coordinateValue (f := f) d c b U (Function.update x a z b)) =
          coordinateValue d c a U z * ∏ b ∈ Finset.univ.erase a, coordinateValue d c b U (x b) :=
      fun z => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun b hb => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    rw [hu, hu, hu, coordinateValue_add, add_mul]
  map_smul U x a m r v := by
    have hu : ∀ z : GradedSection (K a) U,
        (∏ b, coordinateValue (f := f) d c b U (Function.update x a z b)) =
          coordinateValue d c a U z * ∏ b ∈ Finset.univ.erase a, coordinateValue d c b U (x b) :=
      fun z => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun b hb => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    change (∏ b, coordinateValue d c b U _) = f.app U r * ∏ b, coordinateValue d c b U _
    rw [hu, hu, coordinateValue_smul, mul_assoc]
  naturality {U V} h x := by
    change Y.presheaf.map (homOfLE (f.preimage_mono h)).op (∏ a, _) = ∏ a, _
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [coordinateValue, coordinateValue, GradedSection.component_restrict]
    refine (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) _).symm.trans ?_
    exact congrArg (f.app U) (res_app (c a) h _)

end Coordinates

variable (hu : u.IsUniversal) (hX : IsAffineOpen (⊤ : X.Opens)) (hY : IsAffineOpen (⊤ : Y.Opens))
  (hK : ∀ a n, ((K a).X n).IsQuasicoherent) (hT : ∀ n, (T.X n).IsQuasicoherent)

/-- The module of the span of the values on global sections. -/
abbrev valuesSpan (u : ComplexMultilinearMap f K T) (n : ℤ) :
    Submodule Γ(Y, ⊤) Γ(T.X n, ⊤) :=
  Submodule.span Γ(Y, ⊤) (Set.range fun x : ∀ a, GradedSection (K a) ⊤ => u.app ⊤ x n)

include hX hK in
/-- A map killing the values on global sections kills all values. -/
theorem app_value_eq_zero {n : ℤ} {G : Y.Modules} (H : T.X n ⟶ G)
    (h₀ : ∀ x : ∀ a, GradedSection (K a) ⊤, H.app (f ⁻¹ᵁ ⊤) (u.app ⊤ x n) = 0)
    (U : X.Opens) (x : ∀ a, GradedSection (K a) U) :
    H.app (f ⁻¹ᵁ U) (u.app U x n) = 0 := by
  classical
  have hbasic : ∀ (r : Γ(X, ⊤)) (s : Finset ι) (x : ∀ a, GradedSection (K a) (X.basicOpen r)),
      (∀ a, a ∉ s → ∃ y : GradedSection (K a) ⊤, x a = y.restrict (homOfLE (X.basicOpen_le r))) →
      H.app (f ⁻¹ᵁ X.basicOpen r) (u.app (X.basicOpen r) x n) = 0 := by
    intro r s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose y hy using fun a => hx a (Finset.notMem_empty a)
      rw [funext hy, ← u.naturality (homOfLE (X.basicOpen_le r)) y n]
      refine (res_app H (f.preimage_mono (X.basicOpen_le r)) _).symm.trans ?_
      exact (congrArg (G.res _) (h₀ y)).trans (map_zero _)
    | insert a s ha ih =>
      intro x hx
      obtain ⟨⟨m, v⟩, hxa⟩ : ∃ z, z = x a := ⟨_, rfl⟩
      obtain ⟨N, t, ht⟩ := (isLocalizingOn_of_isAffineOpen (M := (K a).X m) hX).exists_lift r v
      let ρ : Γ(X, X.basicOpen r) := X.presheaf.map (homOfLE (X.basicOpen_le r)).op r ^ N
      have hρ : IsUnit (f.app (X.basicOpen r) ρ) :=
        ((RingedSpace.isUnit_res_basicOpen _ r).pow N).map (f.app (X.basicOpen r)).hom
      refine hρ.smul_eq_zero.1 ?_
      have hx₀ : x = Function.update x a ⟨m, v⟩ := by rw [hxa, Function.update_eq_self]
      rw [hx₀, ← Hom.app_smul, ← u.map_smul, ← ht]
      refine ih _ fun b hb => ?_
      by_cases hba : b = a
      · subst hba
        exact ⟨⟨m, t⟩, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hba]
        exact hx b (by simp [hba, hb])
  choose r hr hxr using fun x : U => hX.exists_basicOpen_le x (Set.mem_univ _)
  refine eq_of_forall_res_eq (fun i : U => f ⁻¹ᵁ X.basicOpen (r i))
    (fun i => f.preimage_mono (hr i)) (fun y hy => ?_) fun i => ?_
  · exact Opens.mem_iSup.2 ⟨⟨_, hy⟩, hxr ⟨_, hy⟩⟩
  refine Eq.trans ?_ (show G.res (f.preimage_mono (hr i)) 0 = 0 from map_zero _).symm
  rw [res_app]
  refine (congrArg (H.app _) (u.naturality (homOfLE (hr i)) x n)).trans ?_
  exact hbasic _ Finset.univ _ fun a ha => absurd (Finset.mem_univ a) ha

include hu hX hY hK hT in
/-- **The values on global sections generate.** -/
theorem IsUniversal.span_values_eq_top [QuasiSeparatedSpace Y] (n : ℤ) :
    valuesSpan u n = ⊤ := by
  have := hT n
  let Q : ModuleCat.{u} Γ(Y, ⊤) := ModuleCat.of _ (Γ(T.X n, ⊤) ⧸ valuesSpan u n)
  obtain ⟨q, hq⟩ := hY.exists_toModuleOn (N := T.X n) (P := Q) hY le_rfl
    (valuesSpan u n).mkQ.toAddMonoidHom fun r x => by
      refine ((valuesSpan u n).mkQ.map_smul r x).trans (congrArg (· • _) ?_)
      exact (ConcreteCategory.congr_hom (Y.presheaf.map_id (op ⊤)) r).symm
  have hq₀ : ∀ x : ∀ a, GradedSection (K a) ⊤,
      q.app (f ⁻¹ᵁ ⊤) (u.app ⊤ x n) = 0 := fun x => by
    refine hY.bijective_toModuleOnSection_id.1 (Eq.trans ?_ (map_zero _).symm)
    exact (hq _).trans ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩))
  have h : q = 0 := hu.hom_ext fun U x _ => by
    rw [app_value_eq_zero hX hK q hq₀ U x, Hom.zero_app]
    rfl
  refine eq_top_iff.2 fun t _ => (Submodule.Quotient.mk_eq_zero _).1 ?_
  refine (hq t).symm.trans ?_
  rw [h]
  refine Eq.trans ?_ (map_zero (hY.toModuleOnSection le_rfl (𝟙 (hY.moduleOn.obj Q))))
  rfl

section Basis

variable {β : ι → ℤ → Type u} (b : ∀ a m, β a m → Γ((K a).X m, ⊤))

/-- The tuple of global sections given by a tuple of basis elements. -/
abbrev basisTuple (τ : ∀ a, Σ m, β a m) : ∀ a, GradedSection (K a) ⊤ :=
  fun a => ⟨(τ a).1, b a _ (τ a).2⟩

/-- The value on a tuple of basis elements of total degree `n`. -/
abbrev basisValue (u : ComplexMultilinearMap f K T) (n : ℤ)
    (τ : {τ : ∀ a, Σ m, β a m // ∑ a, (τ a).1 = n}) : Γ(T.X n, ⊤) :=
  u.app ⊤ (basisTuple b τ.1) n

variable {b} (hb : ∀ a m, Submodule.span Γ(X, ⊤) (Set.range (b a m)) = ⊤)

include hb in
/-- The values on tuples of generators generate the values on global sections. -/
theorem app_mem_span_basisValue (n : ℤ) (x : ∀ a, GradedSection (K a) ⊤) :
    (show Γ(T.X n, ⊤) from u.app ⊤ x n) ∈
      Submodule.span Γ(Y, ⊤) (Set.range (basisValue b u n)) := by
  classical
  suffices ∀ (s : Finset ι) (x : ∀ a, GradedSection (K a) ⊤),
      (∀ a, a ∉ s → ∃ i, x a = ⟨(i : Σ m, β a m).1, b a _ i.2⟩) →
      (show Γ(T.X n, ⊤) from u.app ⊤ x n) ∈
        Submodule.span Γ(Y, ⊤) (Set.range (basisValue b u n)) from
    this Finset.univ x fun a ha => absurd (Finset.mem_univ a) ha
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose τ hτ using fun a => hx a (Finset.notMem_empty a)
    obtain rfl : x = basisTuple b τ := funext hτ
    by_cases h : ∑ a, (τ a).1 = n
    · exact Submodule.subset_span ⟨⟨τ, h⟩, rfl⟩
    · rw [u.app_eq_zero ⊤ (basisTuple b τ) n h]
      exact Submodule.zero_mem _
  | insert a s ha ih =>
    intro x hx
    let W := Submodule.span Γ(Y, ⊤) (Set.range (basisValue b u n))
    let S : Submodule Γ(X, ⊤) Γ((K a).X (x a).1, ⊤) :=
      { carrier := {v | (show Γ(T.X n, ⊤) from u.app ⊤ (Function.update x a ⟨(x a).1, v⟩) n) ∈
          Submodule.span Γ(Y, ⊤) (Set.range (basisValue b u n))}
        add_mem' := fun {v w} hv hw => by
          change (show Γ(T.X n, ⊤) from u.app ⊤ (Function.update x a ⟨(x a).1, v + w⟩) n) ∈ W
          rw [u.map_add ⊤ x a _ v w n]
          exact Submodule.add_mem _ hv hw
        zero_mem' := by
          change (show Γ(T.X n, ⊤) from u.app ⊤ (Function.update x a ⟨(x a).1, 0⟩) n) ∈ W
          have h := u.map_add ⊤ x a (x a).1 0 0 n
          rw [add_zero, left_eq_add] at h
          rw [h]
          exact Submodule.zero_mem _
        smul_mem' := fun r v hv => by
          change (show Γ(T.X n, ⊤) from u.app ⊤ (Function.update x a ⟨(x a).1, r • v⟩) n) ∈ W
          rw [u.map_smul ⊤ x a _ r v n]
          exact Submodule.smul_mem _ _ hv }
    suffices S = ⊤ by
      have h : (x a).2 ∈ S := by rw [this]; exact Submodule.mem_top
      simpa only [S, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
        Sigma.eta, Function.update_eq_self] using h
    refine eq_top_iff.2 ((hb a (x a).1).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine ih _ fun c hc => ?_
    by_cases hca : c = a
    · subst hca
      exact ⟨⟨_, i⟩, Function.update_self _ _ _⟩
    · rw [Function.update_of_ne hca]
      exact hx c (by simp [hca, hc])

variable (c : ∀ a m, β a m → ((K a).X m ⟶ structureModule X))
  (hc : ∀ a m i, (show Γ(X, ⊤) from (c a m i).app ⊤ (b a m i)) = 1)
  (hc₀ : ∀ a m i j, i ≠ j → (c a m i).app ⊤ (b a m j) = 0)

include hu hc hc₀ in
/-- The values on tuples of members of families with coordinate functions are independent. -/
theorem IsUniversal.linearIndependent_basisValue (n : ℤ) :
    LinearIndependent Γ(Y, ⊤) (basisValue b u n) := by
  classical
  refine linearIndependent_iff'.2 fun s l hl τ₀ hτ₀ => ?_
  obtain ⟨τ₀, rfl⟩ := τ₀
  let d : ι → ℤ := fun a => (τ₀ a).1
  let G : DegreeMultilinearMap f K (structureModule Y) (∑ a, (τ₀ a).1) :=
    coordinateProduct d fun a => c a _ (τ₀ a).2
  obtain ⟨H, hH, -⟩ := hu _ _ G
  have hG : ∀ τ : {τ : ∀ a, Σ m, β a m // ∑ a, (τ a).1 = ∑ a, (τ₀ a).1},
      (show Γ(Y, ⊤) from H.app ⊤ (basisValue b u _ τ)) = if τ = ⟨τ₀, rfl⟩ then 1 else 0 := by
    intro τ
    refine (hH ⊤ (basisTuple b τ.1)).trans ?_
    change (∏ a, coordinateValue d (fun a => c a _ (τ₀ a).2) a ⊤ (basisTuple b τ.1 a) :
      Γ(Y, f ⁻¹ᵁ ⊤)) = _
    split_ifs with h
    · subst h
      exact Finset.prod_eq_one fun a _ =>
        (coordinateValue_self _ _ a ⊤ _).trans ((congrArg (f.app ⊤) (hc a _ _)).trans
          (_root_.map_one (f.app ⊤).hom))
    · obtain ⟨a, ha⟩ : ∃ a, τ.1 a ≠ τ₀ a := by
        by_contra hh
        push Not at hh
        exact h (Subtype.ext (funext hh))
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      obtain ⟨⟨m, i⟩, hi⟩ : ∃ z, z = τ.1 a := ⟨_, rfl⟩
      rw [show basisTuple b τ.1 a = ⟨m, b a m i⟩ from congrArg (fun z : Σ m, β a m =>
        (⟨z.1, b a _ z.2⟩ : GradedSection (K a) ⊤)) hi.symm]
      rw [← hi] at ha
      by_cases hm : m = d a
      · subst hm
        rw [coordinateValue_self, hc₀ a _ _ i (fun e => ha (Sigma.ext rfl (heq_of_eq e.symm)))]
        exact _root_.map_zero (f.app ⊤).hom
      · exact coordinateValue_of_ne _ _ _ _ _ hm
  have key := congrArg (H.app ⊤) hl
  rw [_root_.map_sum, _root_.map_zero] at key
  simp only [Hom.app_smul] at key
  refine Eq.trans (Eq.symm ?_) (show (show Γ(Y, ⊤) from _) = 0 from key)
  refine (Finset.sum_eq_single ⟨τ₀, rfl⟩ (fun τ _ hτ => ?_) fun h => absurd hτ₀ h).trans ?_
  · change l τ * (show Γ(Y, ⊤) from H.app ⊤ (basisValue b u _ τ)) = 0
    rw [hG, if_neg hτ, mul_zero]
  · change l _ * (show Γ(Y, ⊤) from H.app ⊤ (basisValue b u _ ⟨τ₀, rfl⟩)) = _
    rw [hG, if_pos rfl, mul_one]

include hu hX hY hK hT hb hc hc₀ in
/-- **The values on tuples of basis elements are a basis** of the global sections of the
target. -/
theorem IsUniversal.bijective_linearCombination [QuasiSeparatedSpace Y] (n : ℤ) :
    Function.Bijective (Finsupp.linearCombination Γ(Y, ⊤) (basisValue b u n)) := by
  refine ⟨hu.linearIndependent_basisValue c hc hc₀ n, LinearMap.range_eq_top.1 ?_⟩
  rw [Finsupp.range_linearCombination, ← top_le_iff, ← hu.span_values_eq_top hX hY hK hT n,
    Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact app_mem_span_basisValue hb n x

end Basis

end ComplexMultilinearMap

end AlgebraicGeometry.Scheme
