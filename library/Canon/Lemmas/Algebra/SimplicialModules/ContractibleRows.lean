import Canon.Lemmas.Algebra.SimplicialModules.Cotensor

/-!
# Complexes of simplicial modules with contractible rows

Let `K` be a complex of simplicial modules.  If the homology of `K` vanishes in negative degrees at
every level and the alternating sums of the faces are exact on the terms of positive degree, the
cycles of degree zero have the total homology of `K`.

## Main results

* `SimplicialDifferential.exact_totalMap_zero_of_operators`: contractible simplicial modules.
* `SimplicialDifferential.totalQuasiIsos_of_cycles`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

/-- The alternating sums of the faces are exact on a simplicial module with operators, one for each
simplex of a standard simplex and natural in it, that are zero at the first vertex and the identity
at another one. -/
theorem exact_totalMap_zero_of_operators
    {M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} {p : SimplexCategory}
    (t : ∀ {m : SimplexCategory}, (m ⟶ p) → M.obj (op m) →ₗ[A.obj (op m)] M.obj (op m))
    (ht : ∀ {m m' : SimplexCategory} (θ : m' ⟶ m) (α : m ⟶ p) (x : M.obj (op m)),
      M.map θ.op (t α x) = t (θ ≫ α) (M.map θ.op x))
    (v : ⦋0⦌ ⟶ p)
    (h₀ : ∀ m x, t (toVertex m (SimplexCategory.const ⦋0⦌ p 0)) x = 0)
    (h₁ : ∀ m x, t (toVertex m v) x = x) :
    Function.Exact (totalMap M 0) (totalMap M 0) := by
  refine exact_of_forall_cycle _ (totalMap_totalMap M 0 Limits.comp_zero) fun x hx => ?_
  let h : M ⟶ (cotensor p).obj M := PresheafOfModules.homMk
    { app := fun q => AddCommGrpCat.ofHom
        { toFun := fun x => (⟨fun m α β => t α (M.map β.op x), fun m m' θ α β =>
            (ht θ α _).trans (congrArg (t (θ ≫ α))
              (ConcreteCategory.congr_hom (M.presheaf.map_comp β.op θ.op) x).symm)⟩ :
                naturalFamilies M p q)
          map_zero' := family_ext M p fun m α β =>
            (congrArg (t α) (map_zero (M.presheaf.map β.op).hom)).trans (map_zero _)
          map_add' := fun x y => family_ext M p fun m α β =>
            (congrArg (t α) (map_add (M.presheaf.map β.op).hom x y)).trans (map_add _ _ _) }
      naturality := fun q q' η => AddCommGrpCat.ext fun x => family_ext M p fun m α β =>
        (congrArg (t α) (ConcreteCategory.congr_hom (M.presheaf.map_comp η β.op) x)).symm }
    fun q r x => family_ext M p fun m α β =>
      (congrArg (t α) (M.map_smul β.op r x)).trans ((t α).map_smul _ _)
  have e₀ : h ≫ (vertexEval (SimplexCategory.const ⦋0⦌ p 0)).app M = 0 :=
    PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext fun x => h₀ q.unop _)
  have e₁ : h ≫ (vertexEval v).app M = 𝟙 M :=
    PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (h₁ q.unop _).trans (ConcreteCategory.congr_hom (M.presheaf.map_id q) x))
  let F := PresheafOfModules.toPresheaf.{u} (A ⋙ forget₂ CommRingCat RingCat)
  let a : M ⟶ M :=
    (h ≫ (vertexEval (SimplexCategory.const ⦋0⦌ p 0)).app M ≫ (constants p).app M) ≫
      (vertexEval v).app M
  let b : M ⟶ M := (h ≫ 𝟙 ((cotensor p).obj M)) ≫ (vertexEval v).app M
  let H : SimplicialObject.Homotopy (F.map a) (F.map b) :=
    ((cotensorContraction M p).precomp (F.map h)).postcomp (F.map ((vertexEval v).app M))
  obtain ⟨y, hy⟩ := exists_totalMap_eq_totalHom_sub 0 0 H
    (fun n i z => (map_zero (H.h i).hom).trans rfl) x hx
  have ha : a = 0 := by
    simp only [a]
    rw [reassoc_of% e₀, Limits.zero_comp, Limits.zero_comp]
  have hb : b = 𝟙 M := by
    simp only [b]
    rw [Category.comp_id, e₁]
  refine ⟨-y, ?_⟩
  rw [map_neg, hy, ha, hb, neg_sub]
  refine DFinsupp.ext fun q => ?_
  rw [DirectSum.sub_apply, totalHom_apply, totalHom_apply]
  exact sub_zero _

variable {U K : ModuleComplex A}

/-- The parts of the alternating sum of the faces. -/
theorem sumPart_faceSum (p : ℕ) (x : (sumModule K).obj (op ⦋p + 1⦌)) (n : ℤ) :
    sumPart K (op ⦋p⦌) n (faceSum (sumModule K) p x) =
      faceSum (K.X n) p (sumPart K (op ⦋p + 1⦌) n x) := by
  refine (congrArg _ (faceSum_apply (sumModule K) p x)).trans ((map_sum _ _ _).trans
    ((Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ ?_)).trans
      (faceSum_apply (K.X n) p _).symm))
  exact sumPart_map K (SimplexCategory.δ i).op x n

/-- The parts of the total differential. -/
theorem sumPart_totalMap (x : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌)) (n : ℤ) (p : ℕ) :
    sumPart K (op ⦋p⦌) n (totalMap _ (sumDifferential K) x p) =
      ((-1 : ℤ) ^ p) • (K.d (n + 1) n).app (op ⦋p⦌) (sumPart K (op ⦋p⦌) (n + 1) (x p)) +
        faceSum (K.X n) p (sumPart K (op ⦋p + 1⦌) n (x (p + 1))) := by
  rw [totalMap_apply, map_add, map_zsmul, sumPart_sumDifferential, sumPart_faceSum]

variable (hneg : ∀ (n : ℤ) (p : SimplexCategoryᵒᵖ) (z : (K.X n).obj p), n < 0 →
    (K.d n (n - 1)).app p z = 0 → ∃ w : (K.X (n + 1)).obj p, (K.d (n + 1) n).app p w = z)

include hneg in
/-- At one level, an element whose parts of negative degree are cycles has these parts in common
with a boundary. -/
theorem exists_forall_sumPart_eq (p : SimplexCategoryᵒᵖ) (x : (sumModule K).obj p)
    (hx : ∀ n < 0, (K.d n (n - 1)).app p (sumPart K p n x) = 0) :
    ∃ v : (sumModule K).obj p, ∀ n < 0,
      sumPart K p n ((sumDifferential K).app p v) = sumPart K p n x := by
  have hw : ∀ n : ℤ, ∃ w : (K.X (n + 1)).obj p, n < 0 →
      (K.d (n + 1) n).app p w = sumPart K p n x := fun n => by
    by_cases hn : n < 0
    · obtain ⟨w, hw⟩ := hneg n p _ hn (hx n hn)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose w hw using hw
  obtain ⟨S, hS⟩ := exists_eq_sum_sumOf K p x
  refine ⟨∑ m ∈ S, sumOf K p (m + 1) (w m), fun n hn => ?_⟩
  rw [sumPart_sumDifferential, map_sum, map_sum]
  conv_rhs => rw [hS, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne n m with rfl | hne
  · rw [sumPart_sumOf_same, sumPart_sumOf_same, hw n hn]
  · rw [sumPart_sumOf_ne K hne, sumPart_sumOf_ne K (by omega), map_zero]

include hneg in
/-- An element of the totalization whose boundary has no parts of negative degree has none up to a
boundary. -/
theorem exists_forall_sumPart_sub_eq_zero_of_neg (N : ℕ)
    (x : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌))
    (hx : ∀ n < 0, ∀ p, sumPart K (op ⦋p⦌) n (totalMap _ (sumDifferential K) x p) = 0)
    (hN : ∀ n < 0, ∀ p, N ≤ p → sumPart K (op ⦋p⦌) n (x p) = 0) :
    ∃ w : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌), ∀ n < 0, ∀ p,
      sumPart K (op ⦋p⦌) n ((x - totalMap _ (sumDifferential K) w) p) = 0 := by
  induction N generalizing x with
  | zero => exact ⟨0, fun n hn p => by rw [map_zero, sub_zero, hN n hn p (Nat.zero_le p)]⟩
  | succ N ih =>
    obtain ⟨v, hv⟩ := exists_forall_sumPart_eq hneg (op ⦋N⦌) (x N) fun n hn => by
      have h := hx (n - 1) (by omega) N
      rw [totalMap_apply, map_add, map_zsmul, sumPart_sumDifferential_sub, sumPart_faceSum,
        hN (n - 1) (by omega) (N + 1) le_rfl, map_zero, add_zero] at h
      have h' := congrArg (((-1 : ℤ) ^ N) • ·) h
      simpa [smul_smul, ← mul_pow] using h'
    let w₀ : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌) := DirectSum.of _ N (((-1 : ℤ) ^ N) • v)
    have hD := totalMap_totalMap _ _ (sumDifferential_comp_self K)
    obtain ⟨w, hw⟩ := ih (x - totalMap _ (sumDifferential K) w₀)
      (fun n hn p => by rw [map_sub, hD, sub_zero]; exact hx n hn p) fun n hn p hp => by
        rw [DirectSum.sub_apply, map_sub, totalMap_apply,
          DirectSum.of_eq_of_ne _ _ _ (show p + 1 ≠ N by omega), map_zero, add_zero]
        rcases eq_or_lt_of_le hp with rfl | hlt
        · rw [DirectSum.of_eq_same, map_zsmul, map_zsmul, map_zsmul, smul_smul, ← mul_pow,
            neg_one_mul, neg_neg, one_pow, one_smul, hv n hn, sub_self]
        · rw [DirectSum.of_eq_of_ne _ _ _ hlt.ne', map_zero, smul_zero, map_zero, sub_zero,
            hN n hn p hlt]
    exact ⟨w₀ + w, fun n hn p => by rw [map_add, ← sub_sub]; exact hw n hn p⟩

/-- The parts of an element of the totalization vanish in high degrees. -/
theorem exists_forall_lt_sumPart_eq_zero (x : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌)) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < n → ∀ p, sumPart K (op ⦋p⦌) n (x p) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun n _ p => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    exact ⟨max N N', fun n hn p => by
      rw [DirectSum.add_apply, map_add, hN n (by omega) p, hN' n (by omega) p, add_zero]⟩
  | of q y =>
    obtain ⟨S, hS⟩ := exists_eq_sum_sumOf K (op ⦋q⦌) y
    refine ⟨S.sup Int.toNat, fun n hn p => ?_⟩
    rcases eq_or_ne p q with rfl | hne
    · rw [DirectSum.of_eq_same, hS, map_sum]
      refine Finset.sum_eq_zero fun m hm => sumPart_sumOf_ne K (fun h => ?_) _
      have := Finset.le_sup (f := Int.toNat) hm
      omega
    · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero]

variable (hrow : ∀ n : ℤ, 0 < n → Function.Exact (totalMap (K.X n) 0) (totalMap (K.X n) 0))

include hrow in
/-- An element of the totalization without parts of negative degree whose boundary has none of
positive degree lies in degree zero up to a boundary. -/
theorem exists_forall_sumPart_sub_eq_zero_of_pos (N : ℕ)
    (x : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌))
    (hx : ∀ n > 0, ∀ p, sumPart K (op ⦋p⦌) n (totalMap _ (sumDifferential K) x p) = 0)
    (hx₀ : ∀ n < 0, ∀ p, sumPart K (op ⦋p⦌) n (x p) = 0)
    (hN : ∀ n : ℤ, (N : ℤ) < n → ∀ p, sumPart K (op ⦋p⦌) n (x p) = 0) :
    ∃ w : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌), ∀ n ≠ 0, ∀ p,
      sumPart K (op ⦋p⦌) n ((x - totalMap _ (sumDifferential K) w) p) = 0 := by
  induction N generalizing x with
  | zero =>
    refine ⟨0, fun n hn p => ?_⟩
    rw [map_zero, sub_zero]
    rcases hn.lt_or_gt with h | h
    · exact hx₀ n h p
    · exact hN n h p
  | succ N ih =>
    let r : ⨁ p : ℕ, (K.X (N + 1)).obj (op ⦋p⦌) :=
      DirectSum.map (fun p => sumPart K (op ⦋p⦌) (N + 1)) x
    have hr : ∀ p, r p = sumPart K (op ⦋p⦌) (N + 1) (x p) := fun p => DirectSum.map_apply _ _ _
    obtain ⟨s, hs⟩ := (hrow (N + 1) (by omega) r).1 (DFinsupp.ext fun p => by
      have h := hx (N + 1) (by omega) p
      rw [sumPart_totalMap, hN (N + 1 + 1) (by omega) p, map_zero, smul_zero, zero_add] at h
      rw [totalMap_apply, hr, hr, h, add_zero]
      exact smul_zero _)
    let w₀ : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌) :=
      DirectSum.map (fun p => sumOf K (op ⦋p⦌) (N + 1)) s
    have hw₀ : ∀ p, w₀ p = sumOf K (op ⦋p⦌) (N + 1) (s p) := fun p => DirectSum.map_apply _ _ _
    have hD := totalMap_totalMap _ _ (sumDifferential_comp_self K)
    have hne : ∀ n : ℤ, n ≠ N → n ≠ N + 1 → ∀ p,
        sumPart K (op ⦋p⦌) n (totalMap _ (sumDifferential K) w₀ p) = 0 := fun n hn hn' p => by
      rw [sumPart_totalMap, hw₀, hw₀, sumPart_sumOf_ne K hn', sumPart_sumOf_ne K (by omega),
        map_zero, map_zero, smul_zero, add_zero]
    obtain ⟨w, hw⟩ := ih (x - totalMap _ (sumDifferential K) w₀)
      (fun n hn p => by rw [map_sub, hD, sub_zero]; exact hx n hn p)
      (fun n hn p => by
        rw [DirectSum.sub_apply, map_sub, hx₀ n hn p, hne n (by omega) (by omega) p, sub_zero])
      (fun n hn p => by
        rw [DirectSum.sub_apply, map_sub]
        rcases eq_or_ne n (N + 1) with rfl | hn'
        · have h := congrArg (fun z : ⨁ p : ℕ, (K.X (N + 1)).obj (op ⦋p⦌) => z p) hs
          rw [totalMap_apply, hr] at h
          rw [sumPart_totalMap, hw₀, hw₀, sumPart_sumOf_same, sumPart_sumOf_ne K (by omega),
            map_zero, smul_zero, zero_add, ← h,
            show (0 : K.X (N + 1) ⟶ K.X (N + 1)).app (op ⦋p⦌) (s p) = 0 from rfl, smul_zero,
            zero_add, sub_self]
        · rw [hN n (by omega) p, hne n (by omega) hn' p, sub_zero])
    exact ⟨w₀ + w, fun n hn p => by rw [map_add, ← sub_sub]; exact hw n hn p⟩

include hneg hrow in
/-- **The cycles of degree zero have the total homology of the complex** when the homology vanishes
in negative degrees and the sums of the faces are exact in positive degrees. -/
theorem totalQuasiIsos_of_cycles (f : U ⟶ K)
    (hU : ∀ n ≠ 0, ∀ p, Subsingleton ((U.X n).obj p))
    (hinj : ∀ p, Function.Injective ((f.f 0).app p))
    (hsurj : ∀ (p : SimplexCategoryᵒᵖ) (z : (K.X 0).obj p), (K.d 0 (-1)).app p z = 0 →
      ∃ x, (f.f 0).app p x = z) :
    totalQuasiIsos A f := by
  classical
  have hD := totalMap_totalMap _ _ (sumDifferential_comp_self K)
  have hf : Function.Injective (totalHom _ (sumHom f)) :=
    (injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun p => sum_ext U fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · refine hinj _ ((sumPart_sumHom f _ (x p) 0).symm.trans ?_)
        rw [← totalHom_apply, hx]
        exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm
      · exact (hU n hn _).elim _ _
  have key : ∀ x : ⨁ p : ℕ, (sumModule K).obj (op ⦋p⦌),
      (∀ n ≠ 0, ∀ p, sumPart K (op ⦋p⦌) n (totalMap _ (sumDifferential K) x p) = 0) →
        ∃ w u, totalHom _ (sumHom f) u = x - totalMap _ (sumDifferential K) w := fun x hx => by
    obtain ⟨N, hN⟩ := exists_forall_apply_eq_zero x
    obtain ⟨w, hw⟩ := exists_forall_sumPart_sub_eq_zero_of_neg hneg N x
      (fun n hn => hx n hn.ne) fun n _ p hp => by rw [hN p hp, map_zero]
    obtain ⟨N', hN'⟩ := exists_forall_lt_sumPart_eq_zero (x - totalMap _ (sumDifferential K) w)
    obtain ⟨w', hw'⟩ := exists_forall_sumPart_sub_eq_zero_of_pos hrow N' _
      (fun n hn p => by rw [map_sub, hD, sub_zero]; exact hx n hn.ne' p) hw hN'
    rw [sub_sub, ← map_add] at hw'
    refine ⟨w + w', ?_⟩
    generalize hz : x - totalMap _ (sumDifferential K) (w + w') = z at hw' ⊢
    have hc : ∀ p, ∃ a : (U.X 0).obj (op ⦋p⦌),
        (f.f 0).app (op ⦋p⦌) a = sumPart K (op ⦋p⦌) 0 (z p) := fun p => hsurj _ _ (by
      have h : sumPart K (op ⦋p⦌) (0 - 1) (totalMap _ (sumDifferential K) z p) = 0 := by
        rw [← hz, map_sub, hD, sub_zero]
        exact hx _ (by omega) p
      rw [totalMap_apply, map_add, map_zsmul, sumPart_sumDifferential_sub, sumPart_faceSum,
        hw' (0 - 1) (by omega) (p + 1), map_zero, add_zero] at h
      have h' := congrArg (((-1 : ℤ) ^ p) • ·) h
      simpa [smul_smul, ← mul_pow] using h')
    choose a ha using hc
    refine ⟨DirectSum.mk _ z.support fun p => sumOf U _ 0 (a p), DFinsupp.ext fun p => ?_⟩
    rw [totalHom_apply]
    by_cases hp : p ∈ z.support
    · rw [DirectSum.mk_apply_of_mem hp, sumHom_sumOf, ha]
      refine sum_ext K fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · exact sumPart_sumOf_same K _ 0 _
      · rw [sumPart_sumOf_ne K hn, hw' n hn]
    · rw [DirectSum.mk_apply_of_notMem hp, map_zero, DFinsupp.notMem_support_iff.1 hp]
  refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · obtain ⟨w, u, hu⟩ := key y fun n _ p => by rw [hy, DFinsupp.zero_apply, map_zero]
    refine ⟨u, hf ?_, -w, ?_⟩
    · rw [totalHom_sumHom_totalMap, hu, map_sub, hy, hD, sub_zero, map_zero]
    · rw [hu, map_neg]
      abel
  · obtain ⟨w, u, hu⟩ := key z fun n hn p => by
      rw [hz, totalHom_apply, sumPart_sumHom, (hU n hn _).elim (sumPart U _ n (x p)) 0, map_zero]
    refine ⟨u, hf ?_⟩
    rw [totalHom_sumHom_totalMap, hu, map_sub, hD, sub_zero, hz]

include hneg hrow in
/-- **The cycles of degree zero as a complex**: their inclusion is a total quasi-isomorphism. -/
theorem totalQuasiIsos_mkHomFromSingle
    {M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (φ : M ⟶ K.X 0)
    (hφ : ∀ j, (ComplexShape.down ℤ).Rel 0 j → φ ≫ K.d 0 j = 0)
    (hinj : ∀ p, Function.Injective (φ.app p))
    (hsurj : ∀ (p : SimplexCategoryᵒᵖ) (z : (K.X 0).obj p), (K.d 0 (-1)).app p z = 0 →
      ∃ x, φ.app p x = z) :
    totalQuasiIsos A (HomologicalComplex.mkHomFromSingle φ hφ) := by
  let X := ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj M).X 0
  let e : X ≅ M := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 M
  have hf : ∀ p x, ((HomologicalComplex.mkHomFromSingle φ hφ).f 0).app p x =
      φ.app p (e.hom.app p x) := fun p x => by
    rw [HomologicalComplex.mkHomFromSingle_f]
    rfl
  have he : ∀ p x, e.inv.app p (e.hom.app p x) = x := fun p x =>
    congrArg (fun g : X ⟶ X => g.app p x) e.hom_inv_id
  have he' : ∀ p x, e.hom.app p (e.inv.app p x) = x := fun p x =>
    congrArg (fun g : M ⟶ M => g.app p x) e.inv_hom_id
  refine totalQuasiIsos_of_cycles hneg hrow _ (fun n hn p => ?_) (fun p x y h => ?_)
    fun p z hz => ?_
  · exact ModuleCat.subsingleton_of_isZero ((PresheafOfModules.evaluation _ p).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 M n hn))
  · rw [hf, hf] at h
    rw [← he p x, hinj p h, he]
  · obtain ⟨x, hx⟩ := hsurj p z hz
    exact ⟨e.inv.app p x, by rw [hf, he', hx]⟩

end SimplicialDifferential
