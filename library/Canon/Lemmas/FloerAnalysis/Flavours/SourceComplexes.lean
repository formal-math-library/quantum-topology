import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.Naturality.ModuleComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Linear

/-!
# The flavours as homologies of one complex, a subcomplex and two quotients

The complex `CF^∞` over `F₂[U]` has the pairs `[x, i]` of a generator and an integer as a basis over
`F₂`.  The pairs with `i < 0` span the subcomplex `CF⁻`, the quotient is `CF⁺`, and the kernel of
`U` on `CF⁺` is the complex of the hat flavour.  The homologies of these four complexes are those
that `HeegaardFloer.floerHomology` forms from the levels of the four flavours.

## Main results

* `FloerAnalysis.nonempty_levelHomology_iso`: the statement for any coefficients.
* `HeegaardFloer.nonempty_floerHomology_iso`: the statement for counts of holomorphic disks.
-/

open CategoryTheory Limits HeegaardFloer Polynomial

open scoped Manifold

universe u

noncomputable section

namespace FloerAnalysis

variable {K A B : HomologicalComplex (ModuleCat.{u} (ZMod 2)[X]) (ComplexShape.refl Unit)}
  {M M' : Type u} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup M'] [Module (ZMod 2) M']
  {U δ : Module.End (ZMod 2) M} {U' δ' : Module.End (ZMod 2) M'}

/-- A complex of modules over `F₂[U]` with coordinates in which the variable is `U` and the
differential is `δ` has the homology of `δ`. -/
theorem nonempty_polynomialHomology_iso (e : M ≃+ K.X ())
    (hU : ∀ m, e (U m) = (X : (ZMod 2)[X]) • e m) (hδ : ∀ m, e (δ m) = (K.d () ()).hom (e m)) :
    Nonempty (polynomialHomology U δ ≅ K.homology ()) := by
  have h : Commute U δ := LinearMap.ext fun m => e.injective <| by
    simp only [Module.End.mul_apply, hU, hδ, map_smul]
  have hsq : δ ∘ₗ δ = 0 := LinearMap.ext fun m => e.injective <| by
    rw [LinearMap.comp_apply, hδ, hδ, LinearMap.zero_apply, map_zero]
    exact congrArg (fun g => g.hom (e m)) (K.d_comp_d () () ())
  let : Module (ZMod 2) (K.X ()) := Module.compHom _ (C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] (K.X ()) := ⟨fun r P y => by
    rw [Polynomial.smul_eq_C_mul, mul_smul]; rfl⟩
  let E : Module.AEval' U ≃ₗ[(ZMod 2)[X]] K.X () :=
    LinearEquiv.ofBijective (LinearMap.ofAEval U (e.toAddMonoidHom.toZModLinearMap 2) hU)
      e.bijective
  let i : moduleComplex U δ h hsq ≅ K :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => E.toModuleIso) fun _ _ _ => by
      ext m
      obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective m
      exact (hδ m).symm
  obtain ⟨j, -⟩ := exists_polynomialHomology_iso_moduleComplex h hsq
  exact ⟨j ≪≫ HomologicalComplex.homologyMapIso i ()⟩

/-- A subcomplex that is the image of `I` in coordinates has the source of `I` as coordinates. -/
theorem exists_coordinates_sub {f : A ⟶ B} (hf : Function.Injective (f.f ()).hom) (e : M ≃+ B.X ())
    (hU : ∀ m, e (U m) = (X : (ZMod 2)[X]) • e m) (hδ : ∀ m, e (δ m) = (B.d () ()).hom (e m))
    (I : M' →ₗ[ZMod 2] M) (hI : Function.Injective I) (hIU : ∀ m, I (U' m) = U (I m))
    (hIδ : ∀ m, I (δ' m) = δ (I m))
    (hr : ∀ m, e m ∈ LinearMap.range (f.f ()).hom ↔ m ∈ LinearMap.range I) :
    ∃ e' : M' ≃+ A.X (), (∀ m, e' (U' m) = (X : (ZMod 2)[X]) • e' m) ∧
      ∀ m, e' (δ' m) = (A.d () ()).hom (e' m) := by
  let F := LinearEquiv.ofInjective (f.f ()).hom hf
  let φ : M' →+ LinearMap.range (f.f ()).hom :=
    (e.toAddMonoidHom.comp I.toAddMonoidHom).codRestrict _ fun m => (hr _).2 ⟨m, rfl⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => hI (e.injective (congrArg Subtype.val h)), fun b => ?_⟩
    obtain ⟨m, hm⟩ := (hr (e.symm b)).1 (by rw [e.apply_symm_apply]; exact b.2)
    exact ⟨m, Subtype.ext ((congrArg e hm).trans (e.apply_symm_apply _))⟩
  let e' : M' ≃+ A.X () := (AddEquiv.ofBijective φ hφ).trans F.symm.toAddEquiv
  have he (m : M') : (f.f ()).hom (e' m) = e (I m) :=
    congrArg Subtype.val (F.apply_symm_apply (φ m))
  refine ⟨e', fun m => hf ?_, fun m => hf ?_⟩
  · rw [he, hIU, hU, map_smul, he]
  · rw [he, hIδ, hδ, ← he]
    exact congrArg (fun g => g.hom (e' m)) (f.comm () ())

/-- A quotient complex by the kernel of `R` in coordinates has the target of `R` as coordinates. -/
theorem exists_coordinates_quotient {g : B ⟶ A} (hg : Function.Surjective (g.f ()).hom)
    (e : M ≃+ B.X ()) (hU : ∀ m, e (U m) = (X : (ZMod 2)[X]) • e m)
    (hδ : ∀ m, e (δ m) = (B.d () ()).hom (e m)) (R : M →ₗ[ZMod 2] M') (I : M' →ₗ[ZMod 2] M)
    (hRI : ∀ m, R (I m) = m) (hRU : ∀ m, R (U m) = U' (R m)) (hRδ : ∀ m, R (δ m) = δ' (R m))
    (hr : ∀ m, (g.f ()).hom (e m) = 0 ↔ R m = 0) :
    ∃ e' : M' ≃+ A.X (), (∀ m, e' (R m) = (g.f ()).hom (e m)) ∧
      (∀ m, e' (U' m) = (X : (ZMod 2)[X]) • e' m) ∧
      ∀ m, e' (δ' m) = (A.d () ()).hom (e' m) := by
  let φ : M' →+ A.X () :=
    (g.f ()).hom.toAddMonoidHom.comp (e.toAddMonoidHom.comp I.toAddMonoidHom)
  have h (m : M) : φ (R m) = (g.f ()).hom (e m) := by
    refine sub_eq_zero.1 ?_
    change (g.f ()).hom (e (I (R m))) - _ = 0
    rw [← map_sub, ← map_sub, hr, map_sub, hRI, sub_self]
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun m hm => ?_, fun a => ?_⟩
    · rw [← hRI m]
      exact (hr _).1 hm
    · obtain ⟨b, rfl⟩ := hg a
      exact ⟨R (e.symm b), (h _).trans (by rw [e.apply_symm_apply])⟩
  refine ⟨AddEquiv.ofBijective φ hφ, h, fun m => ?_, fun m => ?_⟩ <;> obtain ⟨m, rfl⟩ :=
    (⟨I m, hRI m⟩ : ∃ n, R n = m) <;> simp only [AddEquiv.ofBijective_apply]
  · rw [← hRU, h, hU, map_smul, h]
  · rw [← hRδ, h, hδ, h]
    exact (congrArg (fun k => k.hom (e m)) (g.comm () ())).symm

section Levels

open FlavourLevels

section Shifts

open Classical in
/-- The shift of the levels by `e`, from the levels in `L` to those in `L'`: the basis element
`[x, i]` goes to `[x, i + e]` when `i + e` is in `L'`, and to zero otherwise. -/
private def levelShift (R : Type) [CommRing R] (G : Type u) (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R : Type} [CommRing R] {G : Type u} {c : G → G → ℤ → R} {L L' : Set ℤ}

open Classical in
/-- The coordinates of the shift of a chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- Multiplication by `U` is the shift of the levels by `-1`. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- The coefficients of the differential of a basis element, when the sum that defines it is
finite. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have h1 : levelDifferential c L (Finsupp.single (x, i) r) =
      r • ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) := by
    rw [levelDifferential, Finsupp.linearCombination_single]
  have h2 : (∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) :=
    AddMonoidHom.map_finsum (Finsupp.applyAddHom (y, k)) hs
  have h3 : ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) =
      c x y ((i : ℤ) - k) := by
    rw [finsum_eq_single _ (y, k)]
    · exact Finsupp.single_eq_same
    · exact fun q hq => Finsupp.single_eq_of_ne hq.symm
  rw [h1, Finsupp.smul_apply, h2, h3, smul_eq_mul]

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply]
    by_cases hi : (i : ℤ) + e ∈ L'
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
          Finsupp.single (x, ⟨(i : ℤ) + e, hi⟩) r := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, levelDifferential_single_apply (c := c) hfin']
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply (c := c) hfin]
        exact congrArg (fun n => r * c x y n)
          (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by omega)
      · rw [dif_neg hk]
        have hlt : (i : ℤ) + e < k := (h i i.2 k k.2).resolve_left fun h' => hk (h'.2 hi)
        have h0 : c x y ((i : ℤ) + e - k) = 0 := hneg _ _ _ (by omega)
        exact ((congrArg (fun s => r * s) h0).trans (mul_zero r)).symm
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      rw [hs, map_zero, Finsupp.zero_apply]
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply (c := c) hfin]
        have hlt : (i : ℤ) + e < k := (h i i.2 k k.2).resolve_left fun h' => hi (h'.1 hk)
        have h0 : c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := hneg _ _ _ (by omega)
        exact (congrArg (fun s => r * s) h0).trans (mul_zero r)
      · rw [dif_neg hk]

end Shifts

variable {G : Type u} [Finite G] {c : G → G → ℤ → ZMod 2}
  {T : ShortComplex (HomologicalComplex (ModuleCat.{u} (ZMod 2)[X]) (ComplexShape.refl Unit))}

/-- **The homologies of the levels of the flavours are those of a complex on all levels, of its
subcomplex of the negative levels, of the quotient and of the kernel of `U` on the quotient.** -/
theorem nonempty_levelHomology_iso (hfin : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hT : T.ShortExact) (e : (G × ℤ →₀ ZMod 2) ≃+ T.X₂.X ())
    (hU : ∀ x i, (X : (ZMod 2)[X]) • e (Finsupp.single (x, i) 1) = e (Finsupp.single (x, i - 1) 1))
    (hd : ∀ x i, (T.X₂.d () ()).hom (e (Finsupp.single (x, i) 1)) =
      ∑ᶠ p : G × ℤ, e (Finsupp.single (p.1, i - p.2) (c x p.1 p.2)))
    (hf : ∀ v, e v ∈ LinearMap.range (T.f.f ()).hom ↔ ∀ x i, 0 ≤ i → v (x, i) = 0) :
    Nonempty (levelHomology c Flavour.infinity.levels ≅ T.X₂.homology ()) ∧
      Nonempty (levelHomology c Flavour.minus.levels ≅ T.X₁.homology ()) ∧
      Nonempty (levelHomology c Flavour.plus.levels ≅ T.X₃.homology ()) ∧
      Nonempty (levelHomology c Flavour.hat.levels ≅
        (kernel ((X : (ZMod 2)[X]) • 𝟙 T.X₃)).homology ()) := by
  have hfL := fun (f : Flavour) x y i (_ : i ∈ f.levels) =>
    finite_of_finite (c := c) hfin f.levels x y i
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels ↔ True := fun i => Iff.rfl
  have hT' := (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT ()
  have hfi : Function.Injective (T.f.f ()).hom := hT'.moduleCat_injective_f
  have hgs : Function.Surjective (T.g.f ()).hom := hT'.moduleCat_surjective_g
  have hex (b : T.X₂.X ()) : (T.g.f ()).hom b = 0 ↔ b ∈ LinearMap.range (T.f.f ()).hom :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT'.exact b).trans Iff.rfl
  let ε : (G × Flavour.infinity.levels →₀ ZMod 2) ≃+ (G × ℤ →₀ ZMod 2) :=
    Finsupp.domCongr ((Equiv.refl G).prodCongr (Equiv.Set.univ ℤ))
  let E := ε.trans e
  have hE1 (p : G × Flavour.infinity.levels) (r : ZMod 2) :
      E (Finsupp.single p r) = e (Finsupp.single (p.1, (p.2 : ℤ)) r) := by
    simp only [E, ε, AddEquiv.trans_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    rfl
  have hEr (v : G × Flavour.infinity.levels →₀ ZMod 2) :
      E v ∈ LinearMap.range (T.f.f ()).hom ↔ ∀ x i, 0 ≤ i → v (x, ⟨i, trivial⟩) = 0 := hf (ε v)
  have h01 (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide
  have hEU (m) : E (lowerLevel (ZMod 2) G _ m) = (X : (ZMod 2)[X]) • E m := by
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero]
    | add v w hv hw => simp only [map_add, smul_add, hv, hw]
    | single p r =>
      obtain rfl | rfl := h01 r
      · simp only [Finsupp.single_zero, map_zero, smul_zero]
      · rw [hE1, hU, lowerLevel, Finsupp.linearCombination_single, one_smul,
          dif_pos (show _ ∈ Flavour.infinity.levels from trivial), hE1]
  have hEd (m) : E (levelDifferential c _ m) = (T.X₂.d () ()).hom (E m) := by
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | single p r =>
      obtain rfl | rfl := h01 r
      · simp only [Finsupp.single_zero, map_zero]
      · rw [hE1, hd, levelDifferential, Finsupp.linearCombination_single, one_smul]
        have hp : (Function.support fun q : G × Flavour.infinity.levels =>
            Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))).Finite := by
          refine (Set.finite_iUnion fun y => (hfin p.1 y).image fun n =>
            ((y, ⟨p.2 - n, trivial⟩) : G × Flavour.infinity.levels)).subset fun q hq => ?_
          refine Set.mem_iUnion.2 ⟨q.1, _, fun h => hq ?_, Prod.ext rfl (Subtype.ext
            (sub_sub_cancel (p.2 : ℤ) q.2))⟩
          exact (congrArg (Finsupp.single q) h).trans (Finsupp.single_zero q)
        refine (E.toAddMonoidHom.map_finsum hp).trans
          (finsum_eq_of_bijective (fun q => (q.1, (p.2 : ℤ) - q.2)) ⟨fun q r h => ?_, fun q => ?_⟩
            fun q => (hE1 _ _).trans (by rw [sub_sub_cancel]))
        · exact Prod.ext (congrArg Prod.fst h :)
            (Subtype.ext (sub_right_injective (congrArg Prod.snd h :)))
        · exact ⟨(q.1, ⟨p.2 - q.2, trivial⟩), Prod.ext rfl (sub_sub_cancel _ _)⟩
  have hcongr {L : Set ℤ} (v : G × L →₀ ZMod 2) (x : G) {i j : ℤ} (h : i = j) :
      (open Classical in if h : i ∈ L then v (x, ⟨i, h⟩) else 0) =
        open Classical in if h : j ∈ L then v (x, ⟨j, h⟩) else 0 := by
    subst h
    rfl
  have hs {L L' : Set ℤ} (v : G × L →₀ ZMod 2) (x : G) (k : L') :
      levelShift (ZMod 2) G 0 L L' v (x, k) =
        open Classical in if h : (k : ℤ) ∈ L then v (x, ⟨k, h⟩) else 0 :=
    (levelShift_apply 0 v x k).trans (hcongr v x (sub_zero _))
  have hs' {L : Set ℤ} (v : G × Flavour.infinity.levels →₀ ZMod 2) (x : G) (k : L) :
      levelShift (ZMod 2) G 0 Flavour.infinity.levels L v (x, k) = v (x, ⟨k, trivial⟩) :=
    (hs v x k).trans (dif_pos (show (k : ℤ) ∈ Flavour.infinity.levels from trivial))
  have hu {L : Set ℤ} (v : G × L →₀ ZMod 2) (x : G) (k : L) :
      lowerLevel (ZMod 2) G L v (x, k) =
        open Classical in if h : (k : ℤ) + 1 ∈ L then v (x, ⟨k + 1, h⟩) else 0 :=
    (levelShift_apply (-1) v x k).trans (hcongr v x (sub_neg_eq_add _ _))
  have hinj {L L' : Set ℤ} (h : L ⊆ L') : Function.Injective (levelShift (ZMod 2) G 0 L L') := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Finsupp.ext fun ⟨x, i⟩ => ?_
    have := DFunLike.congr_fun hv (x, ⟨i, h i.2⟩)
    rwa [hs, dif_pos i.2] at this
  refine ⟨nonempty_polynomialHomology_iso E hEU hEd, ?_, ?_⟩
  · have h₁ (v) : levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        (lowerLevel (ZMod 2) G _ v) = lowerLevel (ZMod 2) G _ (levelShift (ZMod 2) G 0 _ _ v) := by
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      simp only [hs, hu, mM, mI, dite_true]
      split_ifs <;> first | rfl | omega
    have h₂ (v) : E v ∈ LinearMap.range (T.f.f ()).hom ↔ v ∈ LinearMap.range
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) := by
      refine (hEr v).trans ⟨fun h => ⟨levelShift (ZMod 2) G 0 _ _ v, ?_⟩, ?_⟩
      · refine Finsupp.ext fun ⟨x, i⟩ => ?_
        simp only [hs, mM, mI, dite_true]
        split_ifs with hi
        · rfl
        · exact (h x i (not_lt.1 hi)).symm
      · rintro ⟨w, rfl⟩ x i hi
        exact (hs _ _ _).trans (dif_neg (not_lt.2 hi))
    obtain ⟨e', h₃, h₄⟩ := exists_coordinates_sub hfi E hEU hEd
      (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels)
      (hinj fun _ _ => trivial) h₁
      (levelShift_levelDifferential (hfL _) (hfL _) hneg 0
        (fun i hi k hk => by simp only [mM, mI, iff_true] at hi hk ⊢; omega)) h₂
    exact nonempty_polynomialHomology_iso e' h₃ h₄
  · have h₁ (v) : levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels
        (levelShift (ZMod 2) G 0 _ _ v) = v := by
      refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
      simp only [hs, mP, mI, dite_true]
      exact dif_pos hi
    have h₂ (v) : levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels
        (lowerLevel (ZMod 2) G _ v) = lowerLevel (ZMod 2) G _ (levelShift (ZMod 2) G 0 _ _ v) := by
      refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
      have hi' : 0 ≤ i + 1 := ((mP _).1 hi).trans (Int.le_add_one le_rfl)
      simp only [hs, hu, mP, mI, dite_true, hi']
    have h₃ (v) : (T.g.f ()).hom (E v) = 0 ↔
        levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels v = 0 := by
      refine ((hex _).trans (hEr v)).trans ⟨fun h => Finsupp.ext fun ⟨x, i, hi⟩ => ?_,
        fun h x i hi => ?_⟩
      · exact (hs' _ _ _).trans (h x i hi)
      · exact (hs' _ _ _).symm.trans (DFunLike.congr_fun h (x, ⟨i, hi⟩))
    obtain ⟨e', h₀, h₄, h₅⟩ := exists_coordinates_quotient hgs E hEU hEd
      (levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels) _ h₁ h₂
      (levelShift_levelDifferential (hfL _) (hfL _) hneg 0
        (fun i hi k hk => by simp only [mP, mI, true_iff] at hi hk ⊢; omega)) h₃
    refine ⟨nonempty_polynomialHomology_iso e' h₄ h₅, ?_⟩
    let φ : T.X₃ ⟶ T.X₃ := (X : (ZMod 2)[X]) • 𝟙 T.X₃
    have hk : Function.Injective ((kernel.ι φ).f ()).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have hφ (b : T.X₃.X ()) : (X : (ZMod 2)[X]) • b = 0 ↔
        b ∈ LinearMap.range ((kernel.ι φ).f ()).hom :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((HomologicalComplex.exact_iff_degreewise_exact _).1 (ShortComplex.exact_kernel φ) ())
          b).trans Iff.rfl
    have h₆ (v) : levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels
        (lowerLevel (ZMod 2) G _ v) = lowerLevel (ZMod 2) G _ (levelShift (ZMod 2) G 0 _ _ v) := by
      refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
      simp only [hs, hu, mP, mH]
      have := (mP i).1 hi
      split_ifs <;> first | rfl | omega
    have h₇ (v) : e' v ∈ LinearMap.range ((kernel.ι φ).f ()).hom ↔ v ∈ LinearMap.range
        (levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels) := by
      rw [← hφ, ← h₄, map_eq_zero_iff e' e'.injective]
      constructor
      · refine fun h => ⟨levelShift (ZMod 2) G 0 _ _ v, Finsupp.ext fun ⟨x, i, hi⟩ => ?_⟩
        have hi' := (mP i).1 hi
        simp only [hs, mP, mH]
        split_ifs with h0
        · rfl
        · have h1 : (0 : ℤ) ≤ i - 1 := by omega
          have := DFunLike.congr_fun h (x, ⟨i - 1, h1⟩)
          rw [hu] at this
          simpa [mP, hi'] using this.symm
      · rintro ⟨w, rfl⟩
        refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
        have hi' := (mP i).1 hi
        simp only [hs, hu, mP, mH]
        split_ifs <;> first | rfl | omega
    obtain ⟨e'', h₈, h₉⟩ := exists_coordinates_sub hk e' h₄ h₅
      (levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels)
      (hinj fun i hi => ((mH i).1 hi).ge) h₆
      (levelShift_levelDifferential (hfL _) (hfL _) hneg 0
        (fun i hi k hk => by simp only [mH, mP] at hi hk ⊢; omega)) h₇
    exact nonempty_polynomialHomology_iso e'' h₈ h₉

end Levels

end FloerAnalysis

namespace HeegaardFloer

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G : Set ↥(torus a ∩ torus b)} [Finite G]
  {T : ShortComplex (HomologicalComplex (ModuleCat.{u} (ZMod 2)[X]) (ComplexShape.refl Unit))}

/-- **The Heegaard Floer homologies are those of `CF^∞`, of its subcomplex `CF⁻`, of the quotient
`CF⁺` and of the kernel of `U` on `CF⁺`.**  In the short exact sequence `T` the middle term is a
complex of modules over `F₂[U]` with the pairs `[x, i]` as a basis over `F₂`, where
`U [x, i] = [x, i - 1]` and `∂ [x, i] = ∑ #M(φ) [y, i - n_z(φ)]`, a sum with finitely many terms,
and the first term is the subcomplex spanned by the pairs with `i < 0`. -/
theorem nonempty_floerHomology_iso
    (hfin : ∀ x y : G, {n | levelCount SymmetricProductSpace.mk a b z J x.1 y.1 n ≠ 0}.Finite)
    (hT : T.ShortExact) (e : (G × ℤ →₀ ZMod 2) ≃+ T.X₂.X ())
    (hU : ∀ x i, (X : (ZMod 2)[X]) • e (Finsupp.single (x, i) 1) = e (Finsupp.single (x, i - 1) 1))
    (hd : ∀ x i, (T.X₂.d () ()).hom (e (Finsupp.single (x, i) 1)) =
      ∑ᶠ p : G × ℤ, e (Finsupp.single (p.1, i - p.2)
        (levelCount SymmetricProductSpace.mk a b z J x.1 p.1.1 p.2)))
    (hf : ∀ v, e v ∈ LinearMap.range (T.f.f ()).hom ↔ ∀ x i, 0 ≤ i → v (x, i) = 0) :
    Nonempty (floerHomology a b z J .infinity G ≅ T.X₂.homology ()) ∧
      Nonempty (floerHomology a b z J .minus G ≅ T.X₁.homology ()) ∧
      Nonempty (floerHomology a b z J .plus G ≅ T.X₃.homology ()) ∧
      Nonempty (floerHomology a b z J .hat G ≅
        (kernel ((X : (ZMod 2)[X]) • 𝟙 T.X₃)).homology ()) :=
  FloerAnalysis.nonempty_levelHomology_iso (G := G) hfin (fun _ _ _ h => if_pos h) hT e hU hd hf

end HeegaardFloer
