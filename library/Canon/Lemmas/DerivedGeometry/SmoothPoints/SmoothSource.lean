import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothProductLocal
import Canon.Lemmas.RingTheory.FinitePresentationSource
import Canon.Lemmas.RingTheory.SmoothCoverBaseChange

/-!
# Smoothness is local on the source

A map `A → B` of animated algebras is smooth if there are smooth maps out of `B`, jointly surjective
on spectra, whose composites with it are smooth.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, Lemma 3.6.7 of
chapter 2, for affine schemes.

## Main results

* `DerivedGeometry.animatedAlgebras.IsSmooth.of_smooth_cover`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- A map of homotopy groups is a base change, and the map of `π₀` smooth, when, seen at the
vertices of simplices whose last sides are smooth and cover the spectrum of `π₀`, it becomes so. -/
private theorem isSmooth_of_maps {ι : Type*} {m m' : SimplexCategoryᵒᵖ}
    {v : (animatedAlgebras k).obj m'} {i₀ i₁ : Fin (m'.unop.len + 1)} (h : i₀ ≤ i₁)
    {σ : ι → (animatedAlgebras k).obj m} {j₀ j₁ j₂ : Fin (m.unop.len + 1)} (h₀₁ : j₀ ≤ j₁)
    (h₁₂ : j₁ ≤ j₂) {a₀ : ∀ i, (piZeroChain v).obj i₀ ⟶ (piZeroChain (σ i)).obj j₀}
    {a₁ : ∀ i, (piZeroChain v).obj i₁ ⟶ (piZeroChain (σ i)).obj j₁}
    (ha₀ : ∀ i, Function.Bijective (a₀ i).hom) (ha₁ : ∀ i, Function.Bijective (a₁ i).hom)
    (hnat : ∀ i, (piZeroChain v).map (homOfLE h) ≫ a₁ i =
      a₀ i ≫ (piZeroChain (σ i)).map (homOfLE h₀₁))
    (hα : ∀ q i, ∃ (α₀ : homotopyGroup q v i₀ →ₛₗ[(a₀ i).hom.toRingHom] homotopyGroup q (σ i) j₀)
      (α₁ : homotopyGroup q v i₁ →ₛₗ[(a₁ i).hom.toRingHom] homotopyGroup q (σ i) j₁),
      Function.Bijective α₀ ∧ Function.Bijective α₁ ∧
        ∀ x, α₁ (homotopyGroupMap q v h x) = homotopyGroupMap q (σ i) h₀₁ (α₀ x))
    (hρ : ∀ p : PrimeSpectrum ((piZeroChain v).obj i₁), ∃ i, p ∈ Set.range
      (PrimeSpectrum.comap (a₁ i ≫ (piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom))
    (hl : ∀ i, ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom.Smooth ∧
      ∀ q, (homotopyGroupMap q (σ i) h₁₂).IsSemilinearBaseChange)
    (hc : ∀ i, ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom.toRingHom.Smooth ∧
      ∀ q, (homotopyGroupMap q (σ i) (h₀₁.trans h₁₂)).IsSemilinearBaseChange) :
    ((piZeroChain v).map (homOfLE h)).hom.toRingHom.Smooth ∧
      ∀ q, (homotopyGroupMap q v h).IsSemilinearBaseChange := by
  let ψ := fun i => ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom.comp (a₁ i).hom.toRingHom
  let χ := fun i =>
    ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom.toRingHom.comp (a₀ i).hom.toRingHom
  have hχ : ∀ i, (ψ i).comp ((piZeroChain v).map (homOfLE h)).hom.toRingHom = χ i := fun i => by
    have e := congrArg CommAlgCat.Hom.hom ((reassoc_of% (hnat i))
      ((piZeroChain (σ i)).map (homOfLE h₁₂)))
    rw [← Functor.map_comp] at e
    exact congrArg AlgHom.toRingHom e
  have t : ∀ i, RingHomCompTriple ((piZeroChain v).map (homOfLE h)).hom.toRingHom (ψ i) (χ i) :=
    fun i => ⟨hχ i⟩
  have t₁ : ∀ i, RingHomCompTriple (a₁ i).hom.toRingHom
      ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom (ψ i) := fun _ => ⟨rfl⟩
  have t₀ : ∀ i, RingHomCompTriple (a₀ i).hom.toRingHom
      ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom.toRingHom (χ i) := fun _ => ⟨rfl⟩
  have hψ : ∀ i, (ψ i).Smooth := fun i =>
    (RingHom.Smooth.of_bijective (f := (a₁ i).hom.toRingHom) (ha₁ i)).comp (hl i).1
  refine ⟨smooth_of_smooth_cover hψ hρ fun i => (hχ i).symm ▸
    (RingHom.Smooth.of_bijective (f := (a₀ i).hom.toRingHom) (ha₀ i)).comp (hc i).1, fun q => ?_⟩
  choose α₀ α₁ hα₀ hα₁ hn using hα q
  refine isSemilinearBaseChange_of_smooth_cover (χ := χ) (homotopyGroupMap q v h) hψ hρ
    (g := fun i => (homotopyGroupMap q (σ i) h₁₂).comp (α₁ i)) (fun i =>
      (LinearMap.IsSemilinearBaseChange.of_bijective (g := α₁ i) (ha₁ i) (hα₁ i)).comp
        ((hl i).2 q)) fun i => ?_
  have e : (((homotopyGroupMap q (σ i) h₁₂).comp (α₁ i)).comp (homotopyGroupMap q v h) :
      homotopyGroup q v i₀ →ₛₗ[χ i] homotopyGroup q (σ i) j₂) =
      (homotopyGroupMap q (σ i) (h₀₁.trans h₁₂)).comp (α₀ i) := LinearMap.ext fun x =>
    (congrArg (homotopyGroupMap q (σ i) h₁₂) (hn i x)).trans (Subtype.ext
      (congrArg (fun F : (sphereClasses q (σ i)).obj j₀ ⟶ (sphereClasses q (σ i)).obj j₂ =>
        F.hom (α₀ i x).1) ((sphereClasses q (σ i)).map_comp (homOfLE h₀₁) (homOfLE h₁₂))).symm)
  rw [e]
  exact (LinearMap.IsSemilinearBaseChange.of_bijective (g := α₀ i) (ha₀ i) (hα₀ i)).comp
    ((hc i).2 q)

/-- A map of `π₀` of a common face of simplices is smooth, and its maps of homotopy groups are base
changes, when this holds for their last sides, which together cover the spectrum of `π₀`, and for
their long sides. -/
private theorem isSmooth_of_cover {ι : Type*} {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    {v : (animatedAlgebras k).obj m'} {σ : ι → (animatedAlgebras k).obj m}
    (hv : ∀ i, (animatedAlgebras k).map θ (σ i) = v) {i₀ i₁ : Fin (m'.unop.len + 1)} (h : i₀ ≤ i₁)
    {j₂ : Fin (m.unop.len + 1)} (h₁₂ : θ.unop.toOrderHom.monotone.functor.obj i₁ ≤ j₂)
    (hρ : ∀ p : PrimeSpectrum ((piZeroChain v).obj i₁), ∃ i, p ∈ Set.range (PrimeSpectrum.comap
      (pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁ ≫
        (piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom))
    (hl : ∀ i, ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom.Smooth ∧
      ∀ q, (homotopyGroupMap q (σ i) h₁₂).IsSemilinearBaseChange)
    (hc : ∀ i, ((piZeroChain (σ i)).map
        (homOfLE (le_trans (θ.unop.toOrderHom.monotone h) h₁₂))).hom.toRingHom.Smooth ∧
      ∀ q, (homotopyGroupMap q (σ i)
        (le_trans (θ.unop.toOrderHom.monotone h) h₁₂)).IsSemilinearBaseChange) :
    ((piZeroChain v).map (homOfLE h)).hom.toRingHom.Smooth ∧
      ∀ q, (homotopyGroupMap q v h).IsSemilinearBaseChange := by
  refine isSmooth_of_maps h (θ.unop.toOrderHom.monotone h) h₁₂
    (a₀ := fun i => pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₀)
    (a₁ := fun i => pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁)
    (fun i => ConcreteCategory.bijective_of_isIso
      ((eqToHom (piZeroChain_eq_of_map_eq θ (hv i))).app i₀))
    (fun i => ConcreteCategory.bijective_of_isIso
      ((eqToHom (piZeroChain_eq_of_map_eq θ (hv i))).app i₁))
    (fun i => (eqToHom (piZeroChain_eq_of_map_eq θ (hv i))).naturality (homOfLE h))
    (fun q i => ?_) hρ hl hc
  obtain ⟨α, hα, hn⟩ := exists_bijective_homotopyGroup_of_map_eq θ q (hv i)
  exact ⟨α i₀, α i₁, hα i₀, hα i₁, hn i₀ i₁ h⟩

/-- Maps out of an algebra cover its spectrum when they do so up to equalities of objects. -/
private theorem mem_range_comap_of_eqToHom {ι : Type*} {X Y : CommAlgCat.{u} k}
    {Z W : ι → CommAlgCat.{u} k} (A : X = Y) (B : ∀ i, Z i = W i) {f : ∀ i, Y ⟶ Z i}
    {g : ∀ i, X ⟶ W i} (hg : ∀ i, g i = eqToHom A ≫ f i ≫ eqToHom (B i))
    (hf : ∀ p : PrimeSpectrum Y, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i).hom.toRingHom))
    (p : PrimeSpectrum X) : ∃ i, p ∈ Set.range (PrimeSpectrum.comap (g i).hom.toRingHom) := by
  subst A
  obtain rfl : Z = W := funext B
  obtain rfl : g = f := funext fun i => by rw [hg, eqToHom_refl, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  exact hf p

set_option maxHeartbeats 800000 in
/-- **Smoothness is local on the source.**  A map `x → y` of animated algebras is smooth if there
are smooth maps out of `y`, jointly surjective on spectra, whose composites with it are smooth. -/
theorem IsSmooth.of_smooth_cover {ι : Type*} {x y : (animatedAlgebras k) _⦋0⦌}
    {z : ι → (animatedAlgebras k) _⦋0⦌} {g : SSet.Edge x y} {l : ∀ i, SSet.Edge y (z i)}
    {c : ∀ i, SSet.Edge x (z i)} (s : ∀ i, SSet.Edge.CompStruct g (l i) (c i))
    (hl : ∀ i, IsSmooth (l i).edge)
    (hp : ∀ p : PrimeSpectrum (pointRing (piZero k) (𝟙 _) y), ∃ i, p ∈ Set.range
      (PrimeSpectrum.comap (pointMap (piZero k) (𝟙 _) (l i)).hom.toRingHom))
    (hc : ∀ i, IsSmooth (c i).edge) : IsSmooth g.edge := by
  choose _ B hB using fun i => exists_pointHom_comp_eq (s i)
  have h := isSmooth_of_cover (v := (g.edge : (animatedAlgebras k).obj (op ⦋1⦌)))
    (SimplexCategory.δ 2).op (fun i => (s i).d₂) (Fin.zero_le (1 : Fin 2)) (j₂ := (2 : Fin 3))
    (Fin.le_last _) (fun p => ?_) (fun i => ?_) fun i => ?_
  · exact ⟨⟨h.1.flat, h.2⟩, h.1⟩
  · exact mem_range_comap_of_eqToHom (congrArg nerveEquiv (g.map (piZero k)).tgt_eq) B hB hp p
  · have h := (isSmooth_map_iff (s i).simplex (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2)
      rfl rfl (Fin.le_last _)).1 ((congrArg IsSmooth (s i).d₀).mpr (hl i))
    exact ⟨h.2, h.1.2⟩
  · have h := (isSmooth_map_iff (s i).simplex (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2)
      rfl rfl (Fin.zero_le _)).1 ((congrArg IsSmooth (s i).d₁).mpr (hc i))
    exact ⟨h.2, h.1.2⟩

end DerivedGeometry.animatedAlgebras

end
