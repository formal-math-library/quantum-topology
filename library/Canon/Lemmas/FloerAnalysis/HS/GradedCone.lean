/-
A chain map that is an isomorphism on associated graded homology is a filtered equivalence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.FloerAnalysis.HS.ConeContraction

/-!
# From graded isomorphism to filtered equivalence

The mapping cone of such a map, graded through the pairs of generators that the map joins, has a
filtered contraction of degree one; its blocks are a homotopy inverse and the two homotopies.

## Main results

* `FloerAnalysis.HS.areFilteredHomotopyEquivalent_of_sameLevel_bijective`: the equivalence.
* `FloerAnalysis.HS.areFilteredHomotopyEquivalent_of_injective`: the same from injectivity and an
  inequality of dimensions.
-/

noncomputable section

namespace FloerAnalysis.HS

open HeegaardFloer

variable {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {A : G → ℤ} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop}
  {A' : G' → ℤ} {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {R : G → G' → Prop}

/-- Equal vectors are those with zero sum, over the field with two elements. -/
theorem add_eq_zero_iff_eq_of_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {a b : V} :
    a + b = 0 ↔ a = b :=
  ⟨fun h => by rwa [← ZModModule.sub_eq_add, sub_eq_zero] at h,
    fun h => h ▸ ZModModule.add_self a⟩

/-- The degree relation of the cone of a map whose pairs are in `R`: the image of a generator is
one degree below it. -/
def coneDegree (deg : G → G → ℤ → Prop) (deg' : G' → G' → ℤ → Prop) (R : G → G' → Prop) :
    G ⊕ G' → G ⊕ G' → ℤ → Prop
  | .inl x, .inl y, m => deg x y m
  | .inr x, .inr y, m => deg' x y m
  | .inl x, .inr y, m => ∃ u u' a b, R u u' ∧ deg x u a ∧ deg' u' y b ∧ m = a + b + 1
  | .inr y, .inl x, m => ∃ u u' a b, R u u' ∧ deg x u a ∧ deg' u' y b ∧ m = -(a + b + 1)

/-- The differential of the cone of `f`. -/
def coneMap (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2))
    (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    (G ⊕ G' →₀ ZMod 2) →ₗ[ZMod 2] (G ⊕ G' →₀ ZMod 2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).symm.toLinearMap ∘ₗ
    LinearMap.prod (d ∘ₗ LinearMap.fst _ _ _)
      (f ∘ₗ LinearMap.fst _ _ _ + d' ∘ₗ LinearMap.snd _ _ _) ∘ₗ
    (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).toLinearMap

/-- The first component of the cone differential. -/
theorem coneMap_inl (v : G ⊕ G' →₀ ZMod 2) (y : G) :
    coneMap d d' f v (.inl y) = d (v.comapDomain Sum.inl Sum.inl_injective.injOn) y :=
  rfl

/-- The second component of the cone differential. -/
theorem coneMap_inr (v : G ⊕ G' →₀ ZMod 2) (y : G') :
    coneMap d d' f v (.inr y) = f (v.comapDomain Sum.inl Sum.inl_injective.injOn) y +
      d' (v.comapDomain Sum.inr Sum.inr_injective.injOn) y :=
  rfl

/-- The cone of `f` is a relatively graded filtered complex when `f` is a filtered chain map
whose pairs lie in a relation along which degrees agree. -/
theorem isRelativelyGradedComplex_cone (h : IsRelativelyGradedComplex d deg A)
    (h' : IsRelativelyGradedComplex d' deg' A') (hf : f ∘ₗ d = d' ∘ₗ f)
    (hsupp : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x' ∧ A' x' ≤ A x)
    (hdeg : ∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m)) :
    IsRelativelyGradedComplex (coneMap d d' f) (coneDegree deg deg' R) (Sum.elim A A') := by
  have key : ∀ {x z u u' v v' y' a b c e}, R u u' → R v v' → deg x u a → deg' u' y' b →
      deg z v c → deg' v' y' e → deg x z (a + b - e - c) := by
    intro x z u u' v v' y' a b c e hu hv hxu huy hzv hvy
    have huv : deg u v (b + -e) :=
      (hdeg _ _ _ _ _ hu hv).2 (h'.deg_add _ _ _ _ _ huy (h'.deg_symm _ _ _ hvy))
    convert h.deg_add _ _ _ _ _ (h.deg_add _ _ _ _ _ hxu huv) (h.deg_symm _ _ _ hzv) using 1
    ring
  have key' : ∀ {x z' u u' v v' y a b c e}, R u u' → R v v' → deg y u a → deg' u' x b →
      deg y v c → deg' v' z' e → deg' x z' (c + e - a - b) := by
    intro x z' u u' v v' y a b c e hu hv hyu hux hyv hvz
    have huv : deg' u' v' (-a + c) :=
      (hdeg _ _ _ _ _ hu hv).1 (h.deg_add _ _ _ _ _ (h.deg_symm _ _ _ hyu) hyv)
    convert h'.deg_add _ _ _ _ _ (h'.deg_add _ _ _ _ _ (h'.deg_symm _ _ _ hux) huv) hvz using 1
    ring
  refine ⟨?_, exists_grading_of_laws ?_ ?_ ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => Finsupp.ext fun y => ?_
    have hc : ∀ w, (coneMap d d' f w).comapDomain Sum.inl Sum.inl_injective.injOn =
        d (w.comapDomain Sum.inl Sum.inl_injective.injOn) := fun w => Finsupp.ext fun _ => rfl
    have hd := fun w => LinearMap.congr_fun h.d_comp_d w
    have hd' := fun w => LinearMap.congr_fun h'.d_comp_d w
    rcases y with y | y
    · rw [LinearMap.comp_apply, coneMap_inl, hc]
      exact DFunLike.congr_fun (hd _) y
    · have hc' : (coneMap d d' f v).comapDomain Sum.inr Sum.inr_injective.injOn =
          f (v.comapDomain Sum.inl Sum.inl_injective.injOn) +
            d' (v.comapDomain Sum.inr Sum.inr_injective.injOn) := Finsupp.ext fun _ => rfl
      rw [LinearMap.comp_apply, coneMap_inr, hc, hc', map_add, Finsupp.add_apply,
        show d' (d' _) = 0 from hd' _, show f (d _) = d' (f _) from LinearMap.congr_fun hf _,
        Finsupp.zero_apply, add_zero, CharTwo.add_self_eq_zero]
      rfl
  · rintro (x | x)
    exacts [h.deg_self x, h'.deg_self x]
  · rintro (x | x) (y | y) m hm
    · exact h.deg_symm x y m hm
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hm
      exact ⟨u, u', a, b, hu, ha, hb, rfl⟩
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hm
      exact ⟨u, u', a, b, hu, ha, hb, by ring⟩
    · exact h'.deg_symm x y m hm
  · rintro (x | x) (y | y) (z | z) m n hm hn
    · exact h.deg_add x y z m n hm hn
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hn
      exact ⟨u, u', m + a, b, hu, h.deg_add _ _ _ _ _ hm ha, hb, by ring⟩
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hm
      obtain ⟨v, v', c, e, hv, hc, he, rfl⟩ := hn
      show deg x z _
      convert key hu hv ha hb hc he using 1
      ring
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hm
      exact ⟨u, u', a, b + n, hu, ha, h'.deg_add _ _ _ _ _ hb hn, by ring⟩
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hm
      exact ⟨u, u', -n + a, b, hu, h.deg_add _ _ _ _ _ (h.deg_symm _ _ _ hn) ha, hb, by ring⟩
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hm
      obtain ⟨v, v', c, e, hv, hc, he, rfl⟩ := hn
      show deg' x z _
      convert key' hu hv ha hb hc he using 1
      ring
    · obtain ⟨u, u', a, b, hu, ha, hb, rfl⟩ := hn
      exact ⟨u, u', a, b + -m, hu, ha, h'.deg_add _ _ _ _ _ hb (h'.deg_symm _ _ _ hm), by ring⟩
    · exact h'.deg_add x y z m n hm hn
  · rintro (x | x) (y | y) hy <;> rw [Finsupp.mem_support_iff] at hy
    · refine h.deg_of_mem_support x y (Finsupp.mem_support_iff.2 ?_)
      rwa [coneMap_inl, Finsupp.comapDomain_single] at hy
    · refine ⟨x, y, 0, 0, (hsupp x y (Finsupp.mem_support_iff.2 ?_)).1, h.deg_self x,
        h'.deg_self y, by ring⟩
      rwa [coneMap_inr, Finsupp.comapDomain_single, show
        (Finsupp.single (Sum.inl x) (1 : ZMod 2)).comapDomain (Sum.inr : G' → G ⊕ G')
          Sum.inr_injective.injOn = 0 from Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp),
        map_zero, Finsupp.zero_apply, add_zero] at hy
    · exfalso
      rw [coneMap_inl, show (Finsupp.single (Sum.inr x) (1 : ZMod 2)).comapDomain
        (Sum.inl : G → G ⊕ G') Sum.inl_injective.injOn = 0 from
          Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp), map_zero] at hy
      exact hy rfl
    · refine h'.deg_of_mem_support x y (Finsupp.mem_support_iff.2 ?_)
      rwa [coneMap_inr, Finsupp.comapDomain_single, show
        (Finsupp.single (Sum.inr x) (1 : ZMod 2)).comapDomain (Sum.inl : G → G ⊕ G')
          Sum.inl_injective.injOn = 0 from Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp),
        map_zero, Finsupp.zero_apply, zero_add] at hy
  · rintro (x | x) (y | y) hy <;> rw [Finsupp.mem_support_iff] at hy
    · refine h.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 ?_)
      rwa [coneMap_inl, Finsupp.comapDomain_single] at hy
    · refine (hsupp x y (Finsupp.mem_support_iff.2 ?_)).2
      rwa [coneMap_inr, Finsupp.comapDomain_single, show
        (Finsupp.single (Sum.inl x) (1 : ZMod 2)).comapDomain (Sum.inr : G' → G ⊕ G')
          Sum.inr_injective.injOn = 0 from Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp),
        map_zero, Finsupp.zero_apply, add_zero] at hy
    · exfalso
      rw [coneMap_inl, show (Finsupp.single (Sum.inr x) (1 : ZMod 2)).comapDomain
        (Sum.inl : G → G ⊕ G') Sum.inl_injective.injOn = 0 from
          Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp), map_zero] at hy
      exact hy rfl
    · refine h'.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 ?_)
      rwa [coneMap_inr, Finsupp.comapDomain_single, show
        (Finsupp.single (Sum.inr x) (1 : ZMod 2)).comapDomain (Sum.inl : G → G ⊕ G')
          Sum.inl_injective.injOn = 0 from Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp),
        map_zero, Finsupp.zero_apply, zero_add] at hy
  · obtain ⟨s, hs⟩ := h.exists_level_le
    obtain ⟨s', hs'⟩ := h'.exists_level_le
    exact ⟨max s s', Sum.forall.2
      ⟨fun x => le_max_of_le_left (hs x), fun x => le_max_of_le_right (hs' x)⟩⟩

/-- The cone of a map that is bijective on homology is exact. -/
theorem ker_coneMap_le_range (hf : f ∘ₗ d = d' ∘ₗ f)
    (hbij : Function.Bijective (homologyMap f hf)) :
    LinearMap.ker (coneMap d d' f) ≤ LinearMap.range (coneMap d d' f) := by
  intro v hv
  set a := v.comapDomain Sum.inl Sum.inl_injective.injOn
  set b := v.comapDomain Sum.inr Sum.inr_injective.injOn
  have ha : d a = 0 := Finsupp.ext fun y => DFunLike.congr_fun hv (Sum.inl y)
  have hb : f a + d' b = 0 := Finsupp.ext fun y => DFunLike.congr_fun hv (Sum.inr y)
  have hfa : f a = d' b := add_eq_zero_iff_eq_of_two.1 hb
  obtain ⟨c, hc⟩ : a ∈ LinearMap.range d := by
    refine (homologyMk_eq_zero_iff (c := ⟨a, ha⟩)).1 (hbij.1 ?_)
    rw [map_zero, homologyMap_homologyMk, homologyMk_eq_zero_iff]
    exact ⟨b, hfa.symm⟩
  have hker : b + f c ∈ LinearMap.ker d' := by
    have := LinearMap.congr_fun hf c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hc] at this
    rw [LinearMap.mem_ker, map_add, ← this, ← hfa, ZModModule.add_self]
  obtain ⟨q, hq⟩ := hbij.2 (homologyMk d' ⟨_, hker⟩)
  obtain ⟨⟨e, he⟩, rfl⟩ := homologyMk_surjective d q
  rw [homologyMap_homologyMk, homologyMk_eq_iff] at hq
  obtain ⟨b', hb'⟩ := hq
  refine ⟨(Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).symm (c + e, b'),
    Finsupp.ext fun y => ?_⟩
  set w := (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).symm (c + e, b')
  have hwl : w.comapDomain Sum.inl Sum.inl_injective.injOn = c + e :=
    congrArg Prod.fst ((Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).apply_symm_apply _)
  have hwr : w.comapDomain Sum.inr Sum.inr_injective.injOn = b' :=
    congrArg Prod.snd ((Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).apply_symm_apply _)
  rcases y with y | y
  · rw [coneMap_inl, hwl, map_add, hc, LinearMap.mem_ker.1 he, add_zero]
    rfl
  · have : f (c + e) + d' b' = b := by
      rw [map_add, hb', ZModModule.sub_eq_add, show f c + f e + (f e + (b + f c)) =
        b + (f c + f c) + (f e + f e) by abel, ZModModule.add_self, ZModModule.add_self,
        add_zero, add_zero]
    rw [coneMap_inr, hwl, hwr, ← Finsupp.add_apply, this]
    rfl

/-- The associated graded of the cone is the cone of the associated graded. -/
theorem sameLevel_coneMap {Γ : Type*} {A : G → Γ} {A' : G' → Γ} :
    sameLevel (Sum.elim A A') (Sum.elim A A') (coneMap d d' f) =
      coneMap (sameLevel A A d) (sameLevel A' A' d') (sameLevel A A' f) := by
  classical
  have hl : ∀ x : G, (Finsupp.single (Sum.inl x) (1 : ZMod 2)).comapDomain
      (Sum.inr : G' → G ⊕ G') Sum.inr_injective.injOn = 0 :=
    fun x => Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp)
  have hr : ∀ x : G', (Finsupp.single (Sum.inr x) (1 : ZMod 2)).comapDomain
      (Sum.inl : G → G ⊕ G') Sum.inl_injective.injOn = 0 :=
    fun x => Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp)
  refine Counts.ext_entries fun x y => ?_
  rw [projEntries_apply]
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [coneMap_inl, coneMap_inr, Finsupp.comapDomain_single, hl, hr, map_zero,
      Finsupp.zero_apply, add_zero, zero_add, projEntries_apply, Sum.elim_inl, Sum.elim_inr,
      ite_self]

/-- The associated graded of a filtered chain map is a chain map. -/
theorem sameLevel_comm (h : IsRelativelyGradedComplex d deg A)
    (h' : IsRelativelyGradedComplex d' deg' A') (hf : f ∘ₗ d = d' ∘ₗ f)
    (hlev : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, A' x' ≤ A x) :
    sameLevel A A' f ∘ₗ sameLevel A A d = sameLevel A' A' d' ∘ₗ sameLevel A A' f := by
  rw [← sameLevel_comp h.level_le_of_mem_support hlev, hf,
    sameLevel_comp hlev h'.level_le_of_mem_support]

/-- **Graded isomorphism gives equivalence.**  A filtered chain map of degree zero between finite
complexes that is bijective on associated graded homology is a filtered homotopy equivalence with
the relative gradings kept. -/
theorem areFilteredHomotopyEquivalent_of_sameLevel_bijective [Finite G] [Finite G']
    (h : IsRelativelyGradedComplex d deg A) (h' : IsRelativelyGradedComplex d' deg' A')
    (hf : f ∘ₗ d = d' ∘ₗ f)
    (hsupp : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x' ∧ A' x' ≤ A x)
    (hdeg : ∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m))
    (hbij : Function.Bijective (homologyMap (sameLevel A A' f)
      (sameLevel_comm h h' hf fun x x' hx => (hsupp x x' hx).2))) :
    AreFilteredHomotopyEquivalent d deg A d' deg' A' := by
  classical
  have hD := isRelativelyGradedComplex_cone h h' hf hsupp hdeg
  obtain ⟨K, hK, hKs⟩ := exists_filtered_contraction hD (by
    rw [sameLevel_coneMap]
    exact ker_coneMap_le_range _ hbij)
  let pl : (G ⊕ G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
    LinearMap.fst _ _ _ ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).toLinearMap
  let pr : (G ⊕ G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2) :=
    LinearMap.snd _ _ _ ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).toLinearMap
  let il : (G →₀ ZMod 2) →ₗ[ZMod 2] (G ⊕ G' →₀ ZMod 2) := Finsupp.lmapDomain _ _ Sum.inl
  let ir : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G ⊕ G' →₀ ZMod 2) := Finsupp.lmapDomain _ _ Sum.inr
  set D := coneMap d d' f
  have pl_D : ∀ v, pl (D v) = d (pl v) := fun v => Finsupp.ext fun _ => rfl
  have pr_D : ∀ v, pr (D v) = f (pl v) + d' (pr v) := fun v => Finsupp.ext fun _ => rfl
  have pl_il : ∀ v, pl (il v) = v := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_apply Sum.inl_injective v y
  have pr_il : ∀ v, pr (il v) = 0 := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have pl_ir : ∀ v, pl (ir v) = 0 := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have pr_ir : ∀ v, pr (ir v) = v := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_apply Sum.inr_injective v y
  have ext2 : ∀ {v w : G ⊕ G' →₀ ZMod 2}, pl v = pl w → pr v = pr w → v = w := fun h₁ h₂ =>
    (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)).injective (Prod.ext h₁ h₂)
  have D_il : ∀ v, D (il v) = il (d v) + ir (f v) := fun v => ext2
    (by simp only [map_add, pl_D, pl_il, pl_ir, add_zero])
    (by simp only [map_add, pr_D, pl_il, pr_il, pr_ir, map_zero, zero_add, add_zero])
  have D_ir : ∀ v, D (ir v) = ir (d' v) := fun v => ext2
    (by simp only [pl_D, pl_ir, map_zero]) (by simp only [pr_D, pl_ir, pr_ir, map_zero, zero_add])
  have hK' : ∀ v, D (K v) + K (D v) = v := fun v => LinearMap.congr_fun hK v
  have il_single : ∀ x, il (Finsupp.single x 1) = Finsupp.single (Sum.inl x) 1 :=
    fun x => Finsupp.mapDomain_single
  have ir_single : ∀ x, ir (Finsupp.single x 1) = Finsupp.single (Sum.inr x) 1 :=
    fun x => Finsupp.mapDomain_single
  let R' : G → G' → Prop := fun x x' => coneDegree deg deg' R (.inl x) (.inr x') 1
  refine ⟨h, h', f, pl ∘ₗ K ∘ₗ ir, pl ∘ₗ K ∘ₗ il, pr ∘ₗ K ∘ₗ ir, R', ?_, ?_, ?_, ?_, ?_, hf, ?_,
    ?_, ?_⟩
  · exact fun x x' hx => ⟨⟨x, x', 0, 0, (hsupp x x' hx).1, h.deg_self x, h'.deg_self x', by
      ring⟩, (hsupp x x' hx).2⟩
  · intro x' x hx
    rw [Finsupp.mem_support_iff] at hx
    change K (ir (Finsupp.single x' 1)) (.inl x) ≠ 0 at hx
    rw [ir_single] at hx
    exact hKs _ (.inl x) (Finsupp.mem_support_iff.2 hx)
  · rintro x x' y y' m ⟨u, u', a, b, hu, ha, hb, hab⟩ ⟨v, v', c, e, hv, hc, he, hce⟩
    constructor
    · intro hm
      have huv : deg u v (-a + m + c) :=
        h.deg_add _ _ _ _ _ (h.deg_add _ _ _ _ _ (h.deg_symm _ _ _ ha) hm) hc
      convert h'.deg_add _ _ _ _ _ (h'.deg_add _ _ _ _ _ (h'.deg_symm _ _ _ hb)
        ((hdeg _ _ _ _ _ hu hv).1 huv)) he using 1
      omega
    · intro hm
      have huv : deg' u' v' (b + m + -e) :=
        h'.deg_add _ _ _ _ _ (h'.deg_add _ _ _ _ _ hb hm) (h'.deg_symm _ _ _ he)
      convert h.deg_add _ _ _ _ _ (h.deg_add _ _ _ _ _ ha ((hdeg _ _ _ _ _ hu hv).2 huv))
        (h.deg_symm _ _ _ hc) using 1
      omega
  · intro x y hy
    rw [Finsupp.mem_support_iff] at hy
    change K (il (Finsupp.single x 1)) (.inl y) ≠ 0 at hy
    rw [il_single] at hy
    exact hKs _ (.inl y) (Finsupp.mem_support_iff.2 hy)
  · intro x y hy
    rw [Finsupp.mem_support_iff] at hy
    change K (ir (Finsupp.single x 1)) (.inr y) ≠ 0 at hy
    rw [ir_single] at hy
    exact hKs _ (.inr y) (Finsupp.mem_support_iff.2 hy)
  · refine LinearMap.ext fun v => ?_
    have e := congrArg pl (hK' (ir v))
    rw [map_add, pl_D, D_ir, pl_ir, add_eq_zero_iff_eq_of_two] at e
    exact e.symm
  · refine LinearMap.ext fun v => ?_
    have e := congrArg pl (hK' (il v))
    simp only [map_add, pl_D, D_il, pl_il] at e
    show d (pl (K (il v))) + pl (K (il (d v))) = pl (K (ir (f v))) - v
    rw [ZModModule.sub_eq_add, ← add_eq_zero_iff_eq_of_two, show ∀ p q r : G →₀ ZMod 2,
      p + q + (r + v) = p + (q + r) + v from fun p q r => by abel, e]
    exact ZModModule.add_self v
  · refine LinearMap.ext fun v => ?_
    have e := congrArg pr (hK' (ir v))
    simp only [map_add, pr_D, D_ir, pr_ir] at e
    show d' (pr (K (ir v))) + pr (K (ir (d' v))) = f (pl (K (ir v))) - v
    rw [ZModModule.sub_eq_add, ← add_eq_zero_iff_eq_of_two, show ∀ p q r : G' →₀ ZMod 2,
      p + q + (r + v) = r + p + q + v from fun p q r => by abel, e]
    exact ZModModule.add_self v

/-- **Injectivity and dimensions.**  It is enough that the map be injective on associated graded
homology and that the target's dimension be no larger. -/
theorem areFilteredHomotopyEquivalent_of_injective [Finite G] [Finite G']
    (h : IsRelativelyGradedComplex d deg A) (h' : IsRelativelyGradedComplex d' deg' A')
    (hf : f ∘ₗ d = d' ∘ₗ f)
    (hsupp : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x' ∧ A' x' ≤ A x)
    (hdeg : ∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m))
    (hinj : Function.Injective (homologyMap (sameLevel A A' f)
      (sameLevel_comm h h' hf fun x x' hx => (hsupp x x' hx).2)))
    (hdim : Module.finrank (ZMod 2) (differentialHomology (sameLevel A' A' d')) ≤
      Module.finrank (ZMod 2) (differentialHomology (sameLevel A A d))) :
    AreFilteredHomotopyEquivalent d deg A d' deg' A' := by
  have := finite_differentialHomology (sameLevel A A d)
  have := finite_differentialHomology (sameLevel A' A' d')
  refine areFilteredHomotopyEquivalent_of_sameLevel_bijective h h' hf hsupp hdeg ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hdim)).1 hinj

end FloerAnalysis.HS
