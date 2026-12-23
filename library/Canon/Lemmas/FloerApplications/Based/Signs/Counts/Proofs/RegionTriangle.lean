/-
Lemmas only: one triangle at the regions of small translates in any three families of a based
multi-diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionDiscs
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions

/-!
# One triangle at regions of small translates

Let disjoint regions of small translates of three families of an admissible based multi-diagram
meet the second and third family in one circle each.  A disc of the complex structure at a vertex
of the product that is seen at no point of a set dense outside the regions has its components in
them, so is constant.  Hence along families that tend to the complex structure there is eventually
one rigid triangle in the classes of multiplicity zero on that set, also when strands of the first
family cross the regions and when the set does not meet every region of the pairs.

## Main results

* `FarFloer.Based.MultiDiagram.hasPositiveDiscsAt_of_noDisc`: discs at such vertices are seen.
* `FarFloer.Based.Signs.eventually_ncard_regionTriangle`: the count.
-/

open Set Filter Metric Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- Discs at a vertex with no disc in any of the disjoint compact sets about its entries are seen
at points that are dense outside them. -/
theorem MultiDiagram.hasPositiveDiscsAt_of_noDisc {N : ℕ} {M : MultiDiagram N} {p₁ p₂ : Fin N}
    {g : M.Generator p₁ p₂} {K : Fin M.d → Set M.Surface} (hKc : ∀ k, IsCompact (K k))
    (hdisj : Pairwise (onFun Disjoint K)) {D₀ : Set M.Surface}
    (hdense : (⋃ k, K k)ᶜ ⊆ closure D₀)
    (hoff : ∀ p ∈ D₀, p ∉ circleSet (M.curve p₁) ∪ circleSet (M.curve p₂))
    {e : Fin M.d → M.Surface} (he : ∀ k, e k ∈ K k) (hg : g.1 = SymmetricProductSpace.mk e)
    (hno : ∀ k, HasNoDisc (circleSet (M.curve p₁)) (circleSet (M.curve p₂)) (K k) (e k)) :
    M.HasPositiveDiscsAt D₀ g := by
  intro q q' φ hq u hu hne
  by_contra hnone
  push Not at hnone
  have hoff' : ∀ p ∈ D₀, ∀ c, p ∉ (range ∘ M.curve p₁) c ∧ p ∉ (range ∘ M.curve p₂) c :=
    fun p hp c => ⟨fun h => hoff p hp (Or.inl (mem_iUnion.2 ⟨c, h⟩)),
      fun h => hoff p hp (Or.inr (mem_iUnion.2 ⟨c, h⟩))⟩
  have hmult : ∀ p ∈ D₀, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.curve p₁)
      (range ∘ M.curve p₂) p φ 0 := fun p hp => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun c => (hoff' p hp c).1)
      (fun c => (hoff' p hp c).2) φ
    have hle : n ≤ 0 := not_lt.1 fun h => hnone p hp n h hn
    have hnn : 0 ≤ n := MultiAnalyticData.disc_multiplicity_nonneg_complexStructure hu (fun h => by
      obtain ⟨c, hc | hc⟩ := mem_iUnion.1 h
      exacts [(hoff' p hp c).1 hc, (hoff' p hp c).2 hc]) hn
    obtain rfl : n = 0 := le_antisymm hle hnn
    exact hn
  obtain ⟨-, hW, hφ, hhol⟩ := hu
  have havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D₀, p ∉ points (u z) :=
    fun z _ p hp => Stab.notMem_points_of_multiplicity_zero (fun c => (hoff' p hp c).1)
      (fun c => (hoff' p hp c).2) ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩
      hW hhol (hφ.symm ▸ hmult p hp) z
  obtain ⟨z₀, hz₀, hstart⟩ : ∃ z₀ : ℂ, (z₀ = -Complex.I ∨ z₀ = Complex.I) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = z₀ → u z = SymmetricProductSpace.mk e := by
    rcases hq with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun z hz => (hW.1 z hz).trans hg⟩
    · exact ⟨_, Or.inr rfl, fun z hz => (hW.2.1 z hz).trans hg⟩
  have hz₀b : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (by rcases hz₀ with rfl | rfl <;> simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hKc hdisj
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin M.d → ℂ) StandardDisk.smulI u) he hz₀b hstart hdense havoid
  have hedge : ∀ (k : Fin M.d) {c : Fin N} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1),
      u ⟨w, hw⟩ ∈ torus (range ∘ M.curve c) → f k w ∈ circleSet (M.curve c) := fun k c w hw h =>
    Surgery.mem_circleSet_of_mem_torus h (by rw [hfu]; exact mem_points_mk.2 ⟨k, rfl⟩)
  have hconst : ∀ (k : Fin M.d) (z : closedBall (0 : ℂ) 1), f k z = e k := fun k z =>
    hno k (f k) z₀ hz₀ (hfc k) (hfK k) (hfd k) (hfp ⟨z₀, hz₀b⟩ e he (hstart ⟨z₀, hz₀b⟩ rfl) k)
      (fun w hw hre => hedge k (mem_closedBall_zero_iff.2 hw.le) (hW.2.2.1 ⟨w, _⟩ hw hre))
      (fun w hw hre => hedge k (mem_closedBall_zero_iff.2 hw.le) (hW.2.2.2 ⟨w, _⟩ hw hre)) z z.2
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hfu z).trans ((congrArg SymmetricProductSpace.mk
    (funext fun k => (hconst k z).trans (hconst k z').symm)).trans (hfu z').symm))

namespace Signs

/-- **One triangle at the regions of small translates.** -/
theorem eventually_ncard_regionTriangle {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N)
    {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : N.IsAdmissible) (τ : Equiv.Perm (Fin N.d))
    {K E : Fin N.d → Set N.Surface} {Φ : Fin N.d → N.Surface → ℂ} {Ψ : Fin N.d → ℂ → N.Surface}
    {χ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (N.curve i)) (N.curve i k) (N.curve j (τ k))
      (N.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hsecond : ∀ k, circleSet (N.curve j) ∩ K k ⊆ range (N.curve j (τ k)))
    (hthird : ∀ k, circleSet (N.curve l) ∩ K k ⊆ range (N.curve l (τ k)))
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k I)
    {P : Set N.Surface} (hw : range N.w ⊆ P) (hdense : (⋃ k, K k)ᶜ ⊆ closure P)
    (hoff : ∀ q ∈ P, q ∉ circleSet (N.curve i) ∪ circleSet (N.curve j) ∪ circleSet (N.curve l))
    (hPK : ∀ q ∈ P, ∀ k, q ∉ K k)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hJ : ∀ m k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m k))
    (hlim : ∀ k, Tendsto (fun m => J m k) atTop (𝓝 (complexStructurePath _)))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hL : ∀ m, IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J m 0) (J m 1) (J m 2) 1 (L m))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d))) :
    ∀ᶠ m in atTop, {u | ∃ c : N.TriClass x y v,
      (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c μ ↔
        μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) (L m) c}.ncard = 1 := by
  have hother : ∀ k, ∀ q ∈ K k, q ∈ circleSet (N.curve j) ∪ circleSet (N.curve l) →
      q ∈ range (N.curve j (τ k)) ∪ range (N.curve l (τ k)) := fun k q hq h =>
    h.imp (fun h => hsecond k ⟨h, hq⟩) fun h => hthird k ⟨h, hq⟩
  obtain ⟨u, h, hu, -, -, huniq⟩ := HS.exists_translateTriangle (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) τ hR hdisj hother hx hy hv hdense hoff hPK
  obtain ⟨hfred, hindex⟩ :=
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1
  have hmem : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ K k := fun k z hz =>
    (hR k).region.inv_mapsTo hz
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).region.inv_continuousOn
  have hno := fun k => (hR k).hasNoDisc (B := circleSet (N.curve j))
    (C₀ := circleSet (N.curve l)) (subset_iUnion (fun m => range (N.curve i m)) k) (hsecond k)
    (hthird k) ((N.finite_inter hjl).subset (inter_subset_inter
      (subset_iUnion (fun m => range (N.curve j m)) _)
      (subset_iUnion (fun m => range (N.curve l m)) _)))
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ (χ k).source := fun k z hz =>
    (hR k).subset_source (hmem k z hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (χ k).symm (χ k (Ψ k z)) = Ψ k z :=
    fun k z hz => (χ k).left_inv (hsrc k z hz)
  have hcirc : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hR k).directions
  exact eventually_ncard_immersedTriangle Δ hij hjl hil hp hp' hfred hindex h hw
    (fun q hq k => ⟨fun hm => hoff q hq (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩)
    huniq hJ hlim hL hLlim (w := fun k z => χ k (Ψ k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hR k).mem_maximalAtlas)
    (fun k => (χ k).continuousOn.comp (hR k).region.inv_continuousOn (hsrc k))
    (fun k z hz => (χ k).map_source (hsrc k z hz))
    (fun k k' hkk => (hdisj hkk).mono
      (image_subset_iff.2 fun z hz => (congrArg (· ∈ K k) (hback k z hz)).mpr (hmem k z hz))
      (image_subset_iff.2 fun z hz => (congrArg (· ∈ K k') (hback k' z hz)).mpr (hmem k' z hz)))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense
      (fun q hq hm => hoff q hq (Or.inl hm)) (fun k => hmem k _ (by simp)) hx fun k => (hno k).1)
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense
      (fun q hq hm => hoff q hq (hm.elim (fun h => Or.inl (Or.inr h)) Or.inr))
      (fun k => hmem k _ (by simp)) hy fun k => (hno k).2.1)
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense
      (fun q hq hm => hoff q hq (hm.elim (fun h => Or.inl (Or.inl h)) Or.inr))
      (fun k => hmem k _ (by simp)) hv fun k => (hno k).2.2)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw x y v) 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (e1 k t ht).trans (hback k _ (hcirc t)).symm)
    (fun t ht k => (e2 k t ht).trans (hback k _ (hcirc t)).symm)
    (fun t ht k => (e3 k t ht).trans (hback k _ (hcirc t)).symm) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k) (fun k => by simpa using e12 k)
    fun _ => rfl

end Signs

end FarFloer.Based

end
