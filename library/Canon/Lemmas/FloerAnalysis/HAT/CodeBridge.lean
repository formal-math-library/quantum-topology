/-
The generators and the homology of a cell code against those of the tori in the symmetric product.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# From a cell code to the symmetric product

A cell code numbers the crossings of two families of disjoint curves.  A generator of the code, a
set of crossings with one on each curve, is then the same as a point of `T_α ∩ T_β`.  When
moreover the count of holomorphic disks between two such points is the parity of the number of
empty embedded bigons and squares between the two sets, the homology of the code is the hat Floer
homology of the curves.

## Main results

* `FloerAnalysis.CodeBridge.exists_equiv_generators`: the generators.
* `FloerAnalysis.CodeBridge.nonempty_equiv_differentialHomology`: homology of a code against an
  endomorphism with the same entries.
* `FloerAnalysis.CodeBridge.nonempty_equiv_hatFloerHomology`: the hat homology.
-/

open scoped Manifold ContDiff

open HeegaardFloer Function Set

namespace FloerAnalysis

namespace CodeBridge

section Generators

variable {S X : Type*} {m g : ℕ} {circ : Fin m × Bool → Fin g} {q : (Fin g → S) → X}
  {a b : Fin g → Set S} {pt : Fin m → S}

/-- On every lower curve a generator has exactly one crossing. -/
theorem existsUnique_lower {x : Finset (Fin m)} (hx : IsGenerator circ x) (k : Fin g) :
    ∃! p, p ∈ x ∧ circ (p, false) = k := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hx false k)
  refine ⟨p, ?_, fun p' hp' => ?_⟩
  · simpa using Finset.mem_filter.1 (hp ▸ Finset.mem_singleton_self p)
  · exact Finset.mem_singleton.1 (hp ▸ Finset.mem_filter.2 hp')

/-- A generator gives a tuple of crossings that lies on both tori and has the generator as its
set of crossings. -/
theorem exists_tuple (hfib : ∀ p p' : Fin g → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin g), p' = p ∘ σ)
    (hcirc : ∀ p, pt p ∈ a (circ (p, false)) ∧ pt p ∈ b (circ (p, true))) {x : Finset (Fin m)}
    (hx : IsGenerator circ x) :
    ∃ t : Fin g → S, range t = pt '' ↑x ∧ q t ∈ torus.model q a ∩ torus.model q b := by
  choose c hc hcu using fun k => existsUnique_lower hx k
  have hinj : Injective fun k => circ (c k, true) := fun k k' h => by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hx true (circ (c k', true)))
    have h1 : c k = p := Finset.mem_singleton.1 (hp ▸ Finset.mem_filter.2 ⟨(hc k).1, h⟩)
    have h2 : c k' = p := Finset.mem_singleton.1 (hp ▸ Finset.mem_filter.2 ⟨(hc k').1, rfl⟩)
    rw [← (hc k).2, ← (hc k').2, h1, h2]
  let σ : Equiv.Perm (Fin g) :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  refine ⟨pt ∘ c, ?_, ⟨pt ∘ c, fun k => ?_, rfl⟩, ⟨pt ∘ c ∘ σ.symm, fun j => ?_, ?_⟩⟩
  · rw [range_comp]
    congr 1
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (hc k).1, fun hp => ⟨_, (hcu _ p ⟨hp, rfl⟩).symm⟩⟩
  · simpa [(hc k).2] using (hcirc (c k)).1
  · have hj : circ (c (σ.symm j), true) = j := σ.apply_symm_apply j
    simpa [hj] using (hcirc (c (σ.symm j))).2
  · exact ((hfib (pt ∘ c) (pt ∘ c ∘ σ.symm)).2 ⟨σ.symm, rfl⟩).symm

/-- **The generators of a code are the points of the two tori.**  A point corresponds to the set
of the crossings in its tuples. -/
theorem exists_equiv_generators
    (hfib : ∀ p p' : Fin g → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin g), p' = p ∘ σ)
    (hinj : Injective pt) (hrange : ∀ y, y ∈ range pt ↔ y ∈ ⋃ k, a k ∧ y ∈ ⋃ k, b k)
    (hcirc : ∀ p, pt p ∈ a (circ (p, false)) ∧ pt p ∈ b (circ (p, true)))
    (ha : Pairwise (Disjoint on a)) (hb : Pairwise (Disjoint on b)) :
    ∃ e : {x : Finset (Fin m) // IsGenerator circ x} ≃ ↥(torus.model q a ∩ torus.model q b),
      ∀ x t, q t = (e x : X) → range t = pt '' ↑x.1 := by
  classical
  choose t ht htmem using fun x : {x : Finset (Fin m) // IsGenerator circ x} =>
    exists_tuple hfib hcirc x.2
  have hfix : ∀ p p' : Fin g → S, q p = q p' → range p = range p' := fun p p' h => by
    obtain ⟨σ, rfl⟩ := (hfib p p').1 h
    rw [σ.surjective.range_comp]
  let f : {x : Finset (Fin m) // IsGenerator circ x} → ↥(torus.model q a ∩ torus.model q b) :=
    fun x => ⟨q (t x), htmem x⟩
  have hfinj : Injective f := fun x x' h => by
    have h1 : pt '' (↑x.1 : Set (Fin m)) = pt '' ↑x'.1 := by
      rw [← ht x, ← ht x']
      exact hfix _ _ (congrArg Subtype.val h)
    exact Subtype.ext (Finset.coe_injective (image_injective.2 hinj h1))
  have hfsurj : Surjective f := by
    rintro ⟨z, ⟨p, hp, rfl⟩, ⟨p', hp', hpp'⟩⟩
    obtain ⟨σ, rfl⟩ := (hfib p p').1 hpp'.symm
    have hmem : ∀ k, p k ∈ range pt := fun k => (hrange _).2
      ⟨mem_iUnion.2 ⟨k, hp k⟩, mem_iUnion.2 ⟨σ.symm k, by simpa using hp' (σ.symm k)⟩⟩
    choose c hc using hmem
    have hlow : ∀ k, circ (c k, false) = k := fun k => by
      by_contra h
      exact Set.disjoint_left.1 (ha h) (hcirc (c k)).1 ((hc k).symm ▸ hp k)
    have hup : ∀ k, circ (c k, true) = σ.symm k := fun k => by
      by_contra h
      refine Set.disjoint_left.1 (hb h) (hcirc (c k)).2 ?_
      rw [hc k]
      simpa using hp' (σ.symm k)
    have hgen : IsGenerator circ (Finset.univ.image c) := by
      intro s i
      rw [Finset.card_eq_one]
      refine ⟨c (if s then σ i else i), Finset.ext fun p₁ => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        cases s
        · simp [← hk, hlow]
        · simp [← hk, hup]
      · rintro rfl
        refine ⟨⟨_, rfl⟩, ?_⟩
        cases s <;> simp [hlow, hup]
    refine ⟨⟨_, hgen⟩, Subtype.ext ?_⟩
    -- two tuples of distinct crossings with the same set differ by a permutation
    have htinj : ∀ x, Injective (t x) := fun x => by
      have hcard : x.1.card = g := by
        refine (Finset.card_eq_sum_card_fiberwise (f := fun p => circ (p, false))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
        simp [x.2 false]
      have hr : (univ : Set (Fin g)).ncard ≤ (range (t x)).ncard := by
        rw [ht x, ncard_image_of_injective _ hinj, ncard_coe_finset, hcard, ncard_univ,
          Nat.card_fin]
      rw [← injOn_univ]
      exact injOn_of_ncard_image_eq (le_antisymm (ncard_image_le) (image_univ ▸ hr))
    have hpinj : Injective p := fun k k' h => by
      rw [← hlow k, ← hlow k', show c k = c k' from hinj (by rw [hc, hc, h])]
    have hrt : range (t ⟨_, hgen⟩) = range p := by
      rw [ht, Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
      exact congrArg range (funext hc)
    let τ : Equiv.Perm (Fin g) :=
      (Equiv.ofInjective p hpinj).trans ((Equiv.setCongr hrt.symm).trans
        (Equiv.ofInjective _ (htinj _)).symm)
    refine (hfib _ _).2 ⟨τ, funext fun k => ?_⟩
    simp [τ, Equiv.apply_ofInjective_symm]
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun x p hp => ?_⟩
  rw [← ht x]
  exact hfix _ _ hp

/-- The generators of a code read off curves on a surface `T` are the points of the two tori over
any embedding onto `T`. -/
theorem exists_equiv_generators_of_isCellCode {Y : Type*} [TopologicalSpace Y] {T : Set Y}
    {α β : Fin g → Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} (hcode : IsCellCode T (uncurry α) (uncurry β) w edge circ P)
    (hα : ∀ i, range (α i) ⊆ T) {ι : S → Y} (hι : Injective ι) (hT : range ι = T)
    (hα' : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβ' : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hfib : ∀ p p' : Fin g → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin g), p' = p ∘ σ) :
    ∃ pt : Fin m → S, Injective pt ∧
      ∃ e : {x : Finset (Fin m) // IsGenerator circ x} ≃
          ↥(torus.model q (fun i => ι ⁻¹' range (α i)) ∩ torus.model q fun i => ι ⁻¹' range (β i)),
        ∀ x t, q t = (e x : X) → range t = pt '' ↑x.1 := by
  obtain ⟨pt, -, ⟨hinj, hmem⟩, hcirc, -⟩ := hcode
  have hpt : ∀ p, pt p ∈ range ι := fun p => by
    obtain ⟨u, hu⟩ := (hcirc p).1
    exact hT ▸ hα _ ⟨u, hu⟩
  choose pt' hpt' using hpt
  have hinj' : Injective pt' := fun p p' h => hinj (by rw [← hpt' p, ← hpt' p', h])
  refine ⟨pt', hinj', exists_equiv_generators hfib hinj' (fun y => ?_) (fun p => ?_)
    (fun i j hij => (hα' hij).preimage ι) fun i j hij => (hβ' hij).preimage ι⟩
  · have key : y ∈ range pt' ↔ ι y ∈ range pt :=
      ⟨fun ⟨p, hp⟩ => ⟨p, hp ▸ (hpt' p).symm⟩,
        fun ⟨p, hp⟩ => ⟨p, hι ((hpt' p).trans hp)⟩⟩
    rw [key, hmem]
    simp [mem_range, Function.uncurry, mem_preimage]
  · simp only [mem_preimage, hpt' p]
    exact ⟨(hcirc p).1, (hcirc p).2⟩

end Generators

section Homology

variable {m g : ℕ} (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
  (P : Finset (Fin m × ZMod 4))

/-- An endomorphism of the chains on a set that corresponds to the generators of a code, with
the parities of the numbers of bigons and squares as entries, has the homology of the code. -/
theorem nonempty_equiv_differentialHomology {G : Type*}
    (e : {x : Finset (Fin m) // IsGenerator circ x} ≃ G)
    (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (h : ∀ x y, δ (Finsupp.single (e x) 1) (e y) = (polygonCount edge P x.1 y.1 : ZMod 2)) :
    Nonempty (hatHomology edge circ P ≃ₗ[ZMod 2] differentialHomology δ) := by
  classical
  let Φ : ({x : Finset (Fin m) // IsGenerator circ x} → ZMod 2) ≃ₗ[ZMod 2] (G →₀ ZMod 2) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _).symm.trans (Finsupp.domLCongr e)
  have hΦ : ∀ v x, Φ v (e x) = v x := fun v x => by simp [Φ]
  have hcomm : δ ∘ₗ Φ.toLinearMap = Φ.toLinearMap ∘ₗ hatDifferential edge circ P := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
    obtain ⟨y, rfl⟩ := e.surjective z
    have hs : Φ (Pi.single x 1) = Finsupp.single (e x) 1 := by
      refine Finsupp.ext fun z => ?_
      obtain ⟨x', rfl⟩ := e.surjective z
      simp [hΦ, Pi.single_apply, Finsupp.single_apply, eq_comm]
    simp only [LinearMap.coe_comp, LinearMap.coe_single, comp_apply, LinearEquiv.coe_coe, hs, h,
      hΦ, hatDifferential, Matrix.mulVecLin_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hker : (LinearMap.ker (hatDifferential edge circ P)).map Φ.toLinearMap =
      LinearMap.ker δ := by
    ext v
    obtain ⟨v, rfl⟩ := Φ.surjective v
    have := LinearMap.congr_fun hcomm v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    simp [this]
  let ψ := (Φ.submoduleMap (LinearMap.ker (hatDifferential edge circ P))).trans
    (LinearEquiv.ofEq _ _ hker)
  refine ⟨Submodule.Quotient.equiv _ _ ψ ?_⟩
  ext ⟨v, hv⟩
  obtain ⟨v, rfl⟩ := Φ.surjective v
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.submoduleOf, LinearMap.mem_range,
    Submodule.coe_subtype]
  constructor
  · rintro ⟨u, ⟨c, hc⟩, hu⟩
    refine ⟨Φ c, ?_⟩
    have h1 := congrArg Subtype.val hu
    have h2 := LinearMap.congr_fun hcomm c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hc] at h2
    simpa [ψ] using h2.trans h1
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := Φ.surjective c
    have h2 : hatDifferential edge circ P c = v := Φ.injective <|
      ((LinearMap.congr_fun hcomm c).symm.trans hc :)
    refine ⟨⟨v, LinearMap.mem_ker.2 (Φ.injective ?_)⟩, ⟨c, h2⟩, Subtype.ext rfl⟩
    exact ((LinearMap.congr_fun hcomm v).symm.trans (LinearMap.mem_ker.1 hv)).trans
      (map_zero Φ).symm

/-- **The homology of a code is the hat Floer homology**, once the counts of disks between
corresponding generators are the parities of the numbers of bigons and squares. -/
theorem nonempty_equiv_hatFloerHomology {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {k : ℕ} {a b : Fin g → Set S} {w : Fin k → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S g,
      TangentSpace 𝓘(ℝ, Fin g → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (e : {x : Finset (Fin m) // IsGenerator circ x} ≃ ↥(torus a ∩ torus b))
    (h : ∀ x y, (diskCount SymmetricProductSpace.mk a b J (e x : SymmetricProductSpace S g)
        (e y : SymmetricProductSpace S g) fun φ =>
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0) =
      (polygonCount edge P x.1 y.1 : ZMod 2)) :
    Nonempty (hatHomology edge circ P ≃ₗ[ZMod 2] hatFloerHomology a b w J) := by
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    Finite.of_equiv _ e
  rw [HatDifferential.hatFloerHomology_eq]
  exact nonempty_equiv_differentialHomology edge circ P e _ fun x y =>
    (HatDifferential.single_apply (e x) (e y)).trans (h x y)

end Homology

end CodeBridge

end FloerAnalysis
