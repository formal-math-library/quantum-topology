import Canon.Lemmas.ClassicalLanglands.DeRham.Koszul
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The Koszul complex of a coregular family

Let commuting endomorphisms of a module be such that each maps the common kernel of those before
it onto itself.  Then their Koszul complex, in degrees `-n` to `0`, has homology only in degree
`-n`, where it is the common kernel.  As `- ⊗ M` takes the Koszul resolution of `D ⧸ ∑ a i D` to
the Koszul complex of the `a i` acting on `M`, this is the Tor of the two transfer bimodules of a
closed immersion in coordinates, with `M = D ⧸ ∑ D a i`.

## Main results

* `CochainComplex.koszulBottom`: the map from an object killed by the endomorphisms.
* `CochainComplex.quasiIso_koszulBottom`: it is a quasi-isomorphism for the common kernel of a
  coregular family.
-/

noncomputable section

open CategoryTheory Limits

universe w v u

namespace CochainComplex

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {N N' K K' : C}

/-- Two maps into a Koszul complex agree as their coordinates do. -/
theorem koszul_hom_ext {n : ℕ} {f : Fin n → (N ⟶ N)} {h : ∀ i j, f i ≫ f j = f j ≫ f i} {m : ℤ}
    {Z : C} {u v : Z ⟶ (koszulComplex n f h).X m}
    (e : ∀ s, u ≫ koszulProj n f h m s = v ≫ koszulProj n f h m s) : u = v := by
  rw [← Category.comp_id u, ← Category.comp_id v, ← sum_koszulProj_incl n f h m]
  simp only [Preadditive.comp_sum, ← Category.assoc, e]

variable {n : ℕ} (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)

theorem koszulIncl_empty_proj (s : Finset (Fin n)) :
    koszulIncl n f h (-(n : ℤ)) ∅ ≫ koszulProj n f h (-(n : ℤ)) s = if ∅ = s then 𝟙 N else 0 :=
  koszulIncl_proj n f h _ ∅ s (by simp)

/-- The endomorphisms vanish on `K` through `ι`: the map to the bottom of the Koszul complex. -/
def koszulBottom (ι : K ⟶ N) (hι : ∀ i, ι ≫ f i = 0) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) (-(n : ℤ))).obj K ⟶ koszulComplex n f h :=
  HomologicalComplex.mkHomFromSingle (ι ≫ koszulIncl n f h (-(n : ℤ)) ∅) fun k hk => by
    obtain rfl : -(n : ℤ) + 1 = k := hk
    refine koszul_hom_ext fun t => ?_
    simp only [Category.assoc, zero_comp, koszul_d_proj, Preadditive.comp_sum,
      Preadditive.comp_zsmul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc (koszulIncl n f h _ ∅), koszulIncl_empty_proj]
    split_ifs <;> simp [hι i]

theorem koszulBottom_f (ι : K ⟶ N) (hι : ∀ i, ι ≫ f i = 0) :
    (koszulBottom f h ι hι).f (-(n : ℤ)) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) K).hom ≫
        ι ≫ koszulIncl n f h (-(n : ℤ)) ∅ :=
  HomologicalComplex.mkHomFromSingle_f _ _

/-- The bottom map is natural. -/
theorem koszulBottom_map {f' : Fin n → (N' ⟶ N')} (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i)
    (a : N ⟶ N') (ha : ∀ i, f i ≫ a = a ≫ f' i) (b : K ⟶ K') (ι : K ⟶ N) (ι' : K' ⟶ N')
    (hι : ∀ i, ι ≫ f i = 0) (hι' : ∀ i, ι' ≫ f' i = 0) (e : b ≫ ι' = ι ≫ a) :
    koszulBottom f h ι hι ≫ koszulMap h h' a ha =
      (HomologicalComplex.single C (ComplexShape.up ℤ) (-(n : ℤ))).map b ≫
        koszulBottom f' h' ι' hι' := by
  refine HomologicalComplex.from_single_hom_ext ?_
  simp only [HomologicalComplex.comp_f, koszulBottom_f, HomologicalComplex.single_map_f_self,
    Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  refine koszul_hom_ext fun s => ?_
  simp only [Category.assoc]
  rw [koszulMap_proj, ← Category.assoc (koszulIncl n f h _ ∅), koszulIncl_empty_proj,
    koszulIncl_empty_proj]
  split_ifs <;> simp [e]

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The kernel of an endomorphism placed in degree `p`, mapped to the degree below in its cone. -/
def coneKernel (S : ShortComplex C) (p q : ℤ) (hq : p + -1 = q) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) q).obj S.X₁ ⟶
      mappingCone ((HomologicalComplex.single C (ComplexShape.up ℤ) p).map S.g) :=
  HomologicalComplex.mkHomFromSingle
    (S.f ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p S.X₂).inv ≫
      (mappingCone.inl _).v p q hq) fun k hk => by
    obtain rfl : q + 1 = k := hk
    obtain rfl : q + 1 = p := by omega
    simp [mappingCone.inl_v_d _ (q + 1) q (q + 1 + 1) hq (by omega),
      HomologicalComplex.single_map_f_self]

/-- For a short exact complex, the cone of the second map is the first object one degree down. -/
theorem quasiIso_coneKernel {S : ShortComplex C} (hS : S.ShortExact) (p q : ℤ)
    (hq : p + -1 = q) : QuasiIso (coneKernel S p q hq) where
  quasiIsoAt m := by
    have := hS.mono_f
    have := hS.epi_g
    let L := HomologicalComplex.single C (ComplexShape.up ℤ) p
    let φ := L.map S.g
    obtain rfl : q + 1 = p := by omega
    have hzero : ∀ i, i ≠ q → i ≠ q + 1 → IsZero ((mappingCone φ).X i) := fun i h₁ h₂ =>
      (mappingCone.isZero_X_iff φ i).2
        ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
          HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
    -- the differential from degree `q` is `S.g`
    let e : S.X₂ ≅ (mappingCone φ).X q :=
      { hom := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (q + 1) S.X₂).inv ≫
          (mappingCone.inl φ).v (q + 1) q hq
        inv := (mappingCone.fst φ).1.v q (q + 1) rfl ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (q + 1) S.X₂).hom
        hom_inv_id := by simp
        inv_hom_id := by
          rw [← mappingCone.id_X φ q (q + 1) rfl]
          have h0 : (mappingCone.snd φ).v q q (add_zero q) = 0 :=
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (q + 1) S.X₃ q
              (by omega)).eq_of_tgt _ _
          simp [h0] }
    let t : S.X₃ ⟶ (mappingCone φ).X (q + 1) :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (q + 1) S.X₃).inv ≫
        (mappingCone.inr φ).f (q + 1)
    have : Epi t := by
      refine ⟨fun {Z} u v huv => ?_⟩
      refine mappingCone.ext_from φ (q + 1 + 1) (q + 1) rfl
        ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (q + 1) S.X₂ _
          (by omega)).eq_of_src _ _) ?_
      simpa [t] using huv
    have : Mono t := by
      refine ⟨fun {Z} u v huv => ?_⟩
      have h' := huv =≫ ((mappingCone.snd φ).v (q + 1) (q + 1) (add_zero _) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (q + 1) S.X₃).hom)
      simpa [t] using h'
    have hd : e.hom ≫ (mappingCone φ).d q (q + 1) = S.g ≫ t := by
      simp [e, t, φ, L, mappingCone.inl_v_d _ (q + 1) q (q + 1 + 1) hq (by omega),
        HomologicalComplex.single_map_f_self]
    by_cases hm : m = q
    · subst hm
      rw [quasiIsoAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp),
        ShortComplex.quasiIso_iff_of_zeros _ (by simp; rfl) (by simp; rfl)
          ((hzero (m - 1) (by omega) (by omega)).eq_of_src _ _)]
      have hτ : (coneKernel S (m + 1) m hq).f m =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m S.X₁).hom ≫ S.f ≫ e.hom := by
        simp [coneKernel, e, φ, L]
      have ht : IsIso t := isIso_of_mono_of_epi t
      have : IsIso e.hom := e.isIso_hom
      refine ⟨ShortComplex.exact_of_iso ?_ hS.exact, ?_⟩
      · exact ShortComplex.isoMk
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m S.X₁).symm e
          (@asIso _ _ _ _ t ht)
          ((congrArg (_ ≫ ·) hτ).trans (Iso.inv_hom_id_assoc _ _)) hd
      · show Mono ((coneKernel S (m + 1) m hq).f m)
        rw [hτ]
        have : Mono (S.f ≫ e.hom) := mono_comp _ _
        exact mono_comp _ _
    · rw [quasiIsoAt_iff_exactAt _ _
        (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) q S.X₁ m hm)]
      by_cases hm' : m = q + 1
      · subst hm'
        rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 1 + 1) (by simp) (by simp)]
        have : Epi ((mappingCone φ).d q (q + 1)) := by
          have : Epi (e.hom ≫ (mappingCone φ).d q (q + 1)) := by rw [hd]; infer_instance
          exact epi_of_epi e.hom _
        exact (ShortComplex.exact_iff_epi _ ((hzero _ (by omega) (by omega)).eq_of_tgt _ _)).2 this
      · rw [HomologicalComplex.exactAt_iff]
        exact ShortComplex.exact_of_isZero_X₂ _ (hzero m hm hm')

end Abelian

/-- The Koszul complex of a family of which each maps the common kernel of those before it onto
itself is the common kernel in the lowest degree. -/
theorem quasiIso_koszulBottom {R : Type u} [Ring R] : ∀ (n : ℕ) {N K : ModuleCat.{v} R}
    (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) (ι : K ⟶ N)
    (hι : ∀ i, ι ≫ f i = 0), Function.Injective ι →
    (∀ x, (∀ i, (f i).hom x = 0) → x ∈ Set.range ι) →
    (∀ (i : Fin n) x, (∀ l, l < i → (f l).hom x = 0) →
      ∃ y, (∀ l, l < i → (f l).hom y = 0) ∧ (f i).hom y = x) →
    QuasiIso (koszulBottom f h ι hι)
  | 0, N, K, f, h, ι, hι, hinj, hker, _ => by
    have : IsIso ι := (ConcreteCategory.isIso_iff_bijective ι).2
      ⟨hinj, fun x => hker x fun i => i.elim0⟩
    have e : koszulBottom f h ι hι =
        (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).map ι := by
      refine HomologicalComplex.from_single_hom_ext ?_
      refine (koszulBottom_f f h ι hι).trans ?_
      refine Eq.trans ?_ 
        (HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) (j := 0) ι).symm
      simp [koszulIncl, degreeZeroIncl]
      rfl
    rw [e]
    have he := Functor.map_isIso 
      (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0) ι
    exact @quasiIso_of_isIso _ _ _ _ _ _ _ _ he _ _
  | n + 1, N, K, f, h, ι, hι, hinj, hker, hsurj => by
    let S : Submodule R N := ⨅ l : Fin n, LinearMap.ker (f l.castSucc).hom
    let K' : ModuleCat.{v} R := ModuleCat.of R S
    let ι' : K' ⟶ N := ModuleCat.ofHom S.subtype
    have hι' : ∀ l : Fin n, ι' ≫ f l.castSucc = 0 := fun l =>
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 x.2 l))
    have ih := quasiIso_koszulBottom n (fun l => f l.castSucc) (fun _ _ => h _ _) ι' hι'
      Subtype.val_injective
      (fun x hx => ⟨⟨x, (Submodule.mem_iInf _).2 hx⟩, rfl⟩) fun i x hx => by
        obtain ⟨y, hy, hy'⟩ := hsurj i.castSucc x fun l hl =>
          Fin.castSucc_castPred l (Fin.ne_last_of_lt hl) ▸
            hx _ (by simpa [Fin.lt_def] using hl)
        exact ⟨y, fun l hl => hy _ (Fin.castSucc_lt_castSucc_iff.2 hl), hy'⟩
    -- the last endomorphism on the common kernel of the others
    have hlast : ∀ l : Fin n, ∀ x : S, (f l.castSucc).hom ((f (Fin.last n)).hom x) = 0 :=
      fun l x => by
        rw [← ModuleCat.comp_apply, h, ModuleCat.comp_apply]
        exact (congrArg (f (Fin.last n)).hom 
          (congrArg (fun u : K' ⟶ N => u.hom x) (hι' l))).trans (map_zero _)
    let g : K' ⟶ K' := ModuleCat.ofHom ((f (Fin.last n)).hom.restrict fun x hx =>
      (Submodule.mem_iInf _).2 fun l => hlast l ⟨x, hx⟩)
    let j : K ⟶ K' := ModuleCat.ofHom (ι.hom.codRestrict S fun x =>
      (Submodule.mem_iInf _).2 fun l => LinearMap.mem_ker.2
        (congrArg (fun u : K ⟶ N => u.hom x) (hι l.castSucc)))
    have hjg : j ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (congrArg (fun u : K ⟶ N => u.hom x) (hι (Fin.last n))))
    have hT : (ShortComplex.mk j g hjg).ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun (x : S) hx => by
          obtain ⟨z, hz⟩ := hker x fun i => Fin.lastCases (congrArg Subtype.val hx)
            (fun l => congrArg (fun u : K' ⟶ N => u.hom x) (hι' l)) i
          exact ⟨z, Subtype.ext hz⟩
        mono_f := (ModuleCat.mono_iff_injective _).2 fun x y e =>
          hinj (congrArg Subtype.val e)
        epi_g := (ModuleCat.epi_iff_surjective _).2 fun (x : S) => by
          obtain ⟨y, hy, hy'⟩ := hsurj (Fin.last n) x fun l hl => by
            rw [← Fin.castSucc_castPred l (Fin.ne_last_of_lt hl)]
            exact congrArg (fun u : K' ⟶ N => u.hom x) (hι' _)
          exact ⟨⟨y, (Submodule.mem_iInf _).2 fun l => hy _ (Fin.castSucc_lt_last l)⟩,
            Subtype.ext hy'⟩ }
    have hq := quasiIso_coneKernel hT (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ)) (by omega)
    have hb := koszulBottom_map (fun l => f l.castSucc) (fun _ _ => h _ _) (fun _ _ => h _ _)
      (f (Fin.last n)) (fun _ => h _ _) g ι' ι' hι' hι' (ModuleCat.hom_ext rfl)
    have hm := DerivedCategory.quasiIso_mappingCone_map _ _
      (koszulBottom (fun l => f l.castSucc) (fun _ _ => h _ _) ι' hι')
      (koszulBottom (fun l => f l.castSucc) (fun _ _ => h _ _) ι' hι') hb.symm
    have e : koszulBottom f h ι hι = coneKernel (ShortComplex.mk j g hjg) (-(n : ℤ))
        (-((n + 1 : ℕ) : ℤ)) (by omega) ≫ mappingCone.map _ _
          (koszulBottom (fun l => f l.castSucc) (fun _ _ => h _ _) ι' hι')
          (koszulBottom (fun l => f l.castSucc) (fun _ _ => h _ _) ι' hι') hb.symm ≫
            (koszulSnocIso f h).inv := by
      refine HomologicalComplex.from_single_hom_ext ?_
      simp only [HomologicalComplex.comp_f, koszulBottom_f, coneKernel,
        HomologicalComplex.mkHomFromSingle_f, Category.assoc, koszulIncl, Finset.notMem_empty,
        if_false, Finset.card_empty, pow_zero, one_smul]
      congr 1
      have hj : j ≫ ι' = ι := ModuleCat.hom_ext rfl
      rw [← hj]
      simp only [Category.assoc]
      congr 1
      simp [mappingCone.map, koszulBottom_f]
      have he : (∅ : Finset (Fin (n + 1))).initFin = ∅ := by ext; simp
      have key : ∀ p (hp : p + -1 = -((n : ℤ) + 1)), p = -(n : ℤ) →
          koszulIncl n (fun i => f i.castSucc) (fun _ _ => h _ _) p ∅ ≫
              (mappingCone.inl (lastKoszulMap f h)).v p (-((n : ℤ) + 1)) hp =
            koszulIncl n (fun i => f i.castSucc) (fun _ _ => h _ _) (-(n : ℤ)) ∅ ≫
              (mappingCone.inl (lastKoszulMap f h)).v (-(n : ℤ)) (-((n : ℤ) + 1)) (by omega) := by
        rintro p hp rfl
        rfl
      rw [he, reassoc_of% key (-((n : ℤ) + 1) + 1) (by omega) (by omega)]
    rw [e]
    have : QuasiIso (koszulSnocIso f h).inv := inferInstance
    infer_instance

end CochainComplex

end
