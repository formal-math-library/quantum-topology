import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicCriterion
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.LoweredDegree
import Canon.Lemmas.ClassicalLanglands.LineModule.Basic
import Canon.Lemmas.RingTheory.LengthAtPrime

/-!
# Homology of complexes of filtered modules

For two linear maps `d`, `e` of filtered modules over a ring with a differential frame, with
`e ∘ d = 0`, the homology has a good filtration if that of the graded modules is finitely
generated. At a prime outside the characteristic varieties of the homology and of the kernel of `d`
the homology of the graded modules and the kernel of the graded map of `d` have the same length.

## Main results

* `DifferentialFrame.Filtration.exists_isGood_homology`
* `DifferentialFrame.Filtration.length_ker_grMap_eq`
-/

noncomputable section

open Function

namespace DifferentialFrame.Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {A B C : Type*} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
  [AddCommGroup C] [Module D C]

section Maps

variable {F : Φ.Filtration A} {G : Φ.Filtration B} {d : A →ₗ[D] B}
  (hd : ∀ j, ∀ m ∈ F.level j, d m ∈ G.level j)

theorem grMap_comp_lowerSource :
    grMap F G d hd ∘ₗ F.lowerSource G 0 d = F.lowerTarget G 0 d := by
  refine LinearMap.ext fun y => ?_
  induction y using (F.lowered G 0 d).gr_induction with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | cls j x =>
    rw [LinearMap.comp_apply, lowerSource_cls, lowerTarget_cls, grMap_cls]
    exact G.cls_congr rfl rfl

include hd in
theorem surjective_lowerSource_zero : Surjective (F.lowerSource G 0 d) := fun y => by
  induction y using F.gr_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | cls j x =>
    exact ⟨(F.lowered G 0 d).cls j ⟨x, mem_lowered.2 ⟨x.2, hd _ _ x.2⟩⟩, lowerSource_cls _⟩

/-- **The kernel** of the graded map consists of the elements whose images have lower degree. -/
theorem ker_grMap_eq : LinearMap.ker (grMap F G d hd) = LinearMap.range (F.lowerSource G 1 d) := by
  rw [← map_ker_lowerTarget, ← grMap_comp_lowerSource hd, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective (surjective_lowerSource_zero hd)]

/-- **The image** of the graded map consists of the images of elements of the same degree. -/
theorem range_grMap_eq :
    LinearMap.range (grMap F G d hd) = LinearMap.range (F.lowerTarget G 0 d) := by
  rw [← grMap_comp_lowerSource hd, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (surjective_lowerSource_zero hd))]

variable (F G d) in
theorem monotone_range_lowerTarget : Monotone fun r => LinearMap.range (F.lowerTarget G r d) :=
  monotone_nat_of_le_succ fun r => by
    rw [← map_ker_lowerSource]
    exact LinearMap.map_le_range

variable (F G d) in
/-- **Elements of the kernel**: a symbol that comes from elements whose images are arbitrarily much
lower comes from the kernel. -/
theorem mem_range_grComap_ker {y : F.Gr} (h : ∀ r, y ∈ LinearMap.range (F.lowerSource G r d)) :
    y ∈ LinearMap.range (F.grComap (LinearMap.ker d).subtype (Submodule.injective_subtype _)) := by
  refine mem_of_part_mem _ fun j => ?_
  obtain ⟨w, rfl⟩ := h (j + 1)
  obtain ⟨x, hx⟩ := (F.lowered G (j + 1) d).exists_eq_cls_part j w
  have hx' := mem_lowered.1 x.2
  have h0 : d x = 0 := by
    have := hx'.2
    rwa [Nat.sub_self, G.level_zero, AddSubgroup.mem_bot] at this
  rw [part_lowerSource, ← hx, lowerSource_cls]
  exact ⟨(F.comap (LinearMap.ker d).subtype (Submodule.injective_subtype _)).cls j
    ⟨⟨x, h0⟩, hx'.1⟩, grMap_cls _ _ _ _ _ _⟩

variable (F G d) in
theorem range_lowerSource_succ_le (r : ℕ) :
    LinearMap.range (F.lowerSource G (r + 1) d) ≤ LinearMap.range (F.lowerSource G r d) := by
  rw [← map_ker_lowerTarget]
  exact LinearMap.map_le_range

/-- If the images of elements of higher degree are stationary, then so are the elements whose images
have lower degree. -/
theorem range_lowerSource_le {m : ℕ} (hm : ∀ r, m ≤ r →
    LinearMap.range (F.lowerTarget G r d) = LinearMap.range (F.lowerTarget G m d)) (r : ℕ) :
    LinearMap.range (F.lowerSource G (m + 1) d) ≤ LinearMap.range (F.lowerSource G r d) := by
  rcases le_total r (m + 1) with h | h
  · exact antitone_nat_of_succ_le (f := fun r => LinearMap.range (F.lowerSource G r d))
      (range_lowerSource_succ_le F G d) h
  · induction r, h using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
      refine ih.trans (Eq.ge ?_)
      rw [← map_ker_lowerTarget]
      refine LinearMap.map_ker_eq_range_comm ?_
      rw [map_ker_lowerSource, hm r (by omega), hm (r + 1) (by omega)]

/-- **Lengths**: those of the elements with images of lower degree, and of a quotient by the images
of elements of higher degree, change by the same number. -/
theorem exists_lengthAt_eq_add (θ : Ideal (MvPolynomial (Fin n) R)) [θ.IsPrime]
    {L : Submodule (MvPolynomial (Fin n) R) G.Gr}
    (hL : ∀ r, LinearMap.range (F.lowerTarget G r d) ≤ L) (m : ℕ) :
    ∃ δ : ℕ∞, Module.lengthAt θ (LinearMap.range (F.lowerSource G 1 d)) =
        Module.lengthAt θ (LinearMap.range (F.lowerSource G (m + 1) d)) + δ ∧
      Module.lengthAt θ (L ⧸ (LinearMap.range (F.lowerTarget G 0 d)).submoduleOf L) =
        Module.lengthAt θ (L ⧸ (LinearMap.range (F.lowerTarget G m d)).submoduleOf L) + δ := by
  induction m with
  | zero => exact ⟨0, (add_zero _).symm, (add_zero _).symm⟩
  | succ m ih =>
    obtain ⟨δ, h, h'⟩ := ih
    obtain ⟨ε, k, k'⟩ := Module.exists_lengthAt_range_eq_add θ (F.lowerSource G (m + 1) d)
      (F.lowerTarget G (m + 1) d) (hL (m + 1))
    rw [map_ker_lowerTarget] at k
    rw [map_ker_lowerSource] at k'
    exact ⟨ε + δ, by rw [h, k, add_assoc], by rw [h', k', add_assoc]⟩

end Maps

/-- **Outside the characteristic variety** each symbol is killed by a function which does not vanish
there. -/
theorem exists_smul_eq_zero (G : Φ.Filtration B) {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ : θ ∉ Φ.characteristicPrimes B) (y : G.Gr) : ∃ s ∉ θ.asIdeal, s • y = 0 := by
  induction y using G.gr_induction with
  | zero => exact ⟨1, θ.asIdeal.ne_top_iff_one.1 θ.2.ne_top, smul_zero _⟩
  | add y z hy hz =>
    obtain ⟨s, hs, hy⟩ := hy
    obtain ⟨t, ht, hz⟩ := hz
    exact ⟨s * t, θ.2.mul_notMem hs ht, by
      rw [smul_add, mul_comm s t, mul_smul, hy, smul_zero, mul_comm t s, mul_smul, hz,
        smul_zero, add_zero]⟩
  | cls j x =>
    obtain ⟨a, P, hP, hPθ, hPx⟩ := notMem_characteristicPrimes_iff.1 hθ (x : B)
    exact ⟨_, hPθ, by
      rw [G.symbol_smul_cls hP, G.cls_eq_zero_iff]
      show P • (x : B) ∈ G.level (a + j)
      rw [hPx]
      exact zero_mem _⟩

section Complex

variable {F : Φ.Filtration A} {G : Φ.Filtration B} {H : Φ.Filtration C}
  {d : A →ₗ[D] B} {e : B →ₗ[D] C}

variable (G d e) in
/-- The filtration of the kernel of `e`. -/
abbrev kerFiltration : Φ.Filtration (LinearMap.ker e) :=
  G.comap (LinearMap.ker e).subtype (Submodule.injective_subtype _)

variable (G d e) in
/-- The filtration of the homology. -/
abbrev homologyFiltration : Φ.Filtration (d.Homology e) :=
  (G.kerFiltration e).map (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- **Symbols that vanish in the homology** come from images of elements of some higher degree. -/
theorem exists_mem_range_lowerTarget {z : (G.kerFiltration e).Gr}
    (hz : (G.kerFiltration e).grPush (Submodule.mkQ ((LinearMap.range d).submoduleOf _))
      (Submodule.mkQ_surjective _) z = 0) :
    ∃ r, G.grComap (LinearMap.ker e).subtype (Submodule.injective_subtype _) z ∈
      LinearMap.range (F.lowerTarget G r d) := by
  obtain ⟨w, rfl⟩ := ((G.kerFiltration e).grComap_grPush_exact
    ((LinearMap.range d).submoduleOf (LinearMap.ker e)).subtype (Submodule.injective_subtype _)
    (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_subtype])) z).1 hz
  clear hz
  induction w using gr_induction with
  | zero => exact ⟨0, by rw [map_zero, map_zero]; exact zero_mem _⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨max r s, ?_⟩
    rw [map_add, map_add]
    exact add_mem (monotone_range_lowerTarget F G d (le_max_left r s) hr)
      (monotone_range_lowerTarget F G d (le_max_right r s) hs)
  | cls j x =>
    obtain ⟨a, ha⟩ := x.1.2
    obtain ⟨i, hi⟩ := F.exhaustive a
    have hx : d a ∈ G.level (j + 1) := ha ▸ x.2
    have h : a ∈ (F.lowered G i d).level (j + i + 1) :=
      mem_lowered.2 ⟨F.mono' (by omega) hi, G.mono' (by omega) hx⟩
    refine ⟨i, (F.lowered G i d).cls (j + i) ⟨a, h⟩, (lowerTarget_cls _).trans ?_⟩
    rw [grMap_cls, grMap_cls]
    exact G.cls_congr (by omega) ha

/-- **Symbols of kernel elements**: where the graded map of `e` is onto, each element of its kernel
comes from the kernel of `e` after multiplication by a function. -/
theorem exists_smul_mem_range_grComap [IsNoetherianRing R]
    (he : ∀ j, ∀ m ∈ G.level j, e m ∈ H.level j)
    (hH : Module.Finite (MvPolynomial (Fin n) R) (H.Gr ⧸ LinearMap.range (grMap G H e he)))
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ : θ ∉ Module.support (MvPolynomial (Fin n) R)
      (H.Gr ⧸ LinearMap.range (grMap G H e he))) :
    ∃ s ∉ θ.asIdeal, ∀ y ∈ LinearMap.ker (grMap G H e he), s • y ∈
      LinearMap.range (G.grComap (LinearMap.ker e).subtype (Submodule.injective_subtype _)) := by
  obtain ⟨s, hs, hsθ⟩ := Set.not_subset.1 (mt Module.mem_support_iff_of_finite.2 hθ)
  rw [range_grMap_eq] at hs hH
  have hsV : ∀ z : H.Gr, s • z ∈ LinearMap.range (G.lowerTarget H 0 e) := fun z =>
    (Submodule.Quotient.mk_eq_zero _).1 (Module.mem_annihilator.1 hs (Submodule.Quotient.mk z))
  obtain ⟨m, hm⟩ := (monotone_range_lowerTarget G H e).exists_forall_submodule_eq
  refine ⟨s ^ m, fun h => hsθ (θ.2.mem_of_pow_mem _ h), fun y hy => ?_⟩
  rw [ker_grMap_eq] at hy
  have key : ∀ i, s ^ i • y ∈ LinearMap.range (G.lowerSource H (i + 1) e) := fun i => by
    induction i with
    | zero => rwa [pow_zero, one_smul]
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      have h := monotone_range_lowerTarget G H e (Nat.zero_le i)
        (hsV (G.lowerTarget H (i + 1) e w))
      dsimp only at h
      rw [← map_ker_lowerSource] at h
      obtain ⟨u, hu, hu'⟩ := h
      rw [← map_ker_lowerTarget, pow_succ', mul_smul, ← hw]
      refine ⟨s • w - u, ?_, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hu', sub_self]
      · rw [map_sub, map_smul, LinearMap.mem_ker.1 hu, sub_zero]
  exact mem_range_grComap_ker G H e fun r => range_lowerSource_le hm r (key m)

/-- **Filtrations of the homology**: if the homology of the graded modules is finitely generated,
then the homology has a good filtration whose graded module is killed by the same symbols. -/
theorem exists_isGood_homology [IsNoetherianRing R]
    (hd : ∀ j, ∀ m ∈ F.level j, d m ∈ G.level j) (he : ∀ j, ∀ m ∈ G.level j, e m ∈ H.level j)
    (hde : e ∘ₗ d = 0)
    (hE : Module.Finite (MvPolynomial (Fin n) R) ((grMap F G d hd).Homology (grMap G H e he))) :
    ∃ K : Φ.Filtration (d.Homology e), K.IsGood ∧
      Module.annihilator (MvPolynomial (Fin n) R)
        ((grMap F G d hd).Homology (grMap G H e he)) ≤
      Module.annihilator (MvPolynomial (Fin n) R) K.Gr := by
  let p := (G.kerFiltration e).grPush (Submodule.mkQ ((LinearMap.range d).submoduleOf _))
    (Submodule.mkQ_surjective _)
  have hp : Surjective p := (G.kerFiltration e).grPush_surjective _ _
  let i := G.grComap (LinearMap.ker e).subtype (Submodule.injective_subtype _)
  have hi : ∀ z, grMap G H e he (i z) = 0 := fun z => by
    induction z using gr_induction with
    | zero => rw [map_zero, map_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | cls j x =>
      rw [grMap_cls, grMap_cls, cls_eq_zero_iff]
      show e x.1 ∈ H.level j
      rw [LinearMap.mem_ker.1 x.1.2]
      exact zero_mem _
  let φ : (G.kerFiltration e).Gr →ₗ[MvPolynomial (Fin n) R]
      (grMap F G d hd).Homology (grMap G H e he) :=
    (Submodule.mkQ _).comp (i.codRestrict (LinearMap.ker (grMap G H e he)) hi)
  have hφ : LinearMap.ker φ ≤ LinearMap.ker p := fun z hz => by
    obtain ⟨a, ha⟩ : (⟨i z, hi z⟩ : LinearMap.ker (grMap G H e he)) ∈
        (LinearMap.range (grMap F G d hd)).submoduleOf _ :=
      (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hz)
    change grMap F G d hd a = i z at ha
    refine eq_zero_of_part_eq_zero _ fun j => ?_
    obtain ⟨x, hx⟩ := (G.kerFiltration e).exists_eq_cls_part j z
    obtain ⟨b, hb⟩ := F.exists_eq_cls_part j a
    have h : (x.1 : B) - d b ∈ G.level j := by
      have h1 := congrArg (G.part j) ha
      rw [← grMap_part, ← grMap_part, ← hx, ← hb, grMap_cls, grMap_cls, eq_comm,
        cls_eq_cls_iff] at h1
      exact h1
    rw [← grMap_part, ← hx, grMap_cls, cls_eq_zero_iff, mem_map_level]
    have hb' : d b ∈ LinearMap.ker e := LinearMap.congr_fun hde b
    refine ⟨x.1 - ⟨d b, hb'⟩, h, ?_⟩
    rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨b, rfl⟩
  refine ⟨G.homologyFiltration d e, ?_, fun s hs => Module.mem_annihilator.2 fun y => ?_⟩
  · have : Module.Finite (MvPolynomial (Fin n) R) ((G.kerFiltration e).Gr ⧸ LinearMap.ker φ) :=
      Module.Finite.equiv φ.quotKerEquivRange.symm
    exact Module.Finite.of_surjective ((LinearMap.ker φ).liftQ p hφ)
      (fun y => (hp y).imp' (Submodule.Quotient.mk) fun z hz => hz)
  · obtain ⟨z, rfl⟩ := hp y
    rw [← map_smul]
    refine LinearMap.mem_ker.1 (hφ (LinearMap.mem_ker.2 ?_))
    rw [map_smul]
    exact Module.mem_annihilator.1 hs _

/-- **Lengths at a point outside the characteristic varieties**: where the kernel of `d` and the
homology vanish, the kernel of the graded map of `d` and the homology of the graded modules have the
same length. -/
theorem length_ker_grMap_eq [IsNoetherianRing R]
    (hd : ∀ j, ∀ m ∈ F.level j, d m ∈ G.level j) (he : ∀ j, ∀ m ∈ G.level j, e m ∈ H.level j)
    (hde : e ∘ₗ d = 0)
    (hE : Module.Finite (MvPolynomial (Fin n) R) ((grMap F G d hd).Homology (grMap G H e he)))
    (hH : Module.Finite (MvPolynomial (Fin n) R) (H.Gr ⧸ LinearMap.range (grMap G H e he)))
    (θ : PrimeSpectrum (MvPolynomial (Fin n) R))
    (h₁ : θ ∉ Module.support (MvPolynomial (Fin n) R) (H.Gr ⧸ LinearMap.range (grMap G H e he)))
    (hd' : θ ∉ Φ.characteristicPrimes (LinearMap.ker d))
    (hde' : θ ∉ Φ.characteristicPrimes (d.Homology e)) :
    Module.length (Localization.AtPrime θ.asIdeal)
        (LocalizedModule.AtPrime θ.asIdeal (LinearMap.ker (grMap F G d hd))) =
      Module.length (Localization.AtPrime θ.asIdeal)
        (LocalizedModule.AtPrime θ.asIdeal
          ((grMap F G d hd).Homology (grMap G H e he))) := by
  set L := LinearMap.ker (grMap G H e he)
  have hL : ∀ r, LinearMap.range (F.lowerTarget G r d) ≤ L := by
    rintro r _ ⟨y, rfl⟩
    induction y using gr_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | cls j x =>
      rw [LinearMap.mem_ker, lowerTarget_cls, grMap_cls, cls_eq_zero_iff]
      show e (d x) ∈ H.level (j - r)
      rw [show e (d x) = 0 from LinearMap.congr_fun hde (x : A)]
      exact zero_mem _
  have hW : Monotone fun r => (LinearMap.range (F.lowerTarget G r d)).submoduleOf L :=
    fun _ _ h => Submodule.comap_mono (monotone_range_lowerTarget F G d h)
  have hE' : Module.Finite (MvPolynomial (Fin n) R)
      (L ⧸ (LinearMap.range (F.lowerTarget G 0 d)).submoduleOf L) := by
    rw [← range_grMap_eq hd]
    exact hE
  obtain ⟨m, hm⟩ := hW.exists_forall_submodule_eq
  have hm' : ∀ r, m ≤ r →
      LinearMap.range (F.lowerTarget G r d) = LinearMap.range (F.lowerTarget G m d) :=
    fun r hr => le_antisymm (fun x hx => (hm r hr).le (show ⟨x, hL r hx⟩ ∈ _ from hx))
      (monotone_range_lowerTarget F G d hr)
  obtain ⟨δ, h, h'⟩ := exists_lengthAt_eq_add (F := F) (G := G) (d := d) θ.asIdeal hL m
  show Module.lengthAt θ.asIdeal _ = Module.lengthAt θ.asIdeal _
  rw [(Submodule.quotEquivOfEq _ _ (by rw [range_grMap_eq hd])).lengthAt_eq θ.asIdeal, h',
    (LinearEquiv.ofEq _ _ (ker_grMap_eq hd)).lengthAt_eq θ.asIdeal, h,
    Module.lengthAt_eq_zero, Module.lengthAt_eq_zero]
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨s, hs, hsL⟩ := exists_smul_mem_range_grComap he hH h₁
    obtain ⟨z, hz⟩ := hsL x x.2
    obtain ⟨t, ht, htz⟩ := (G.homologyFiltration d e).exists_smul_eq_zero hde'
      ((G.kerFiltration e).grPush _ (Submodule.mkQ_surjective _) z)
    rw [← map_smul] at htz
    obtain ⟨r, hr⟩ := exists_mem_range_lowerTarget (F := F) htz
    refine ⟨t * s, θ.2.mul_notMem ht hs, ?_⟩
    rw [← hx, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show (t * s) • (x : G.Gr) ∈ LinearMap.range (F.lowerTarget G m d)
    rw [mul_smul, ← hz, ← map_smul, ← hm' _ (le_max_left m r)]
    exact monotone_range_lowerTarget F G d (le_max_right m r) hr
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := mem_range_grComap_ker F G d fun r => range_lowerSource_le hm' r hy
    obtain ⟨s, hs, hsw⟩ := exists_smul_eq_zero _ hd' w
    exact ⟨s, hs, Subtype.ext (by rw [Submodule.coe_smul, ← map_smul, hsw, map_zero]; rfl)⟩

end Complex

end DifferentialFrame.Filtration
