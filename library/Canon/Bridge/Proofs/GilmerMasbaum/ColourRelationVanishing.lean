/-
The colour relation at an odd level kills the vectors of fillings.
-/
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourReflection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVectorKilling

/-!
# The colour relation is negligible

Let `a` be a primitive `2p`-th root of unity, `p = 2d + 1`.  A component of a link in space coloured
by a multiple of `S_d - S_(d-1)` makes the bracket zero, so it makes zero the invariants of closed
3-manifolds and the vectors of fillings: the skein vectors depend on the colours only modulo that
relation.

## Main results

* `Canon.Skein.SpaceBracket.spaceBracket_threadEach_colourRel_eq_zero`: the bracket in space;
* `Canon.ClosedOrientedManifold.exists_pairFunctional_colourRel`: the closed manifolds;
* `Canon.WeightedBordism.skeinVector_threadEach_congr`: colours modulo the relation.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

/-- A functional that kills every link with one colour on a component kills every link with a
multiple of that colour on a component: the component is split into two parallel copies. -/
theorem SkeinModule.apply_threadEach_mul_eq_zero {R : Type*} [CommRing R] {A : Rˣ}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
    (f : SkeinModule o R A →ₗ[R] R) {T : R[X]}
    (hT : ∀ (L : FramedLink (𝓡 3) M) (P : Fin L.numComponents → R[X]) i, P i = T →
      f (SkeinModule.threadEach o A L P) = 0)
    (L : FramedLink (𝓡 3) M) (i : Fin L.numComponents) (P : Fin L.numComponents → R[X])
    (Q : R[X]) (hP : P i = T * Q) : f (SkeinModule.threadEach o A L P) = 0 := by
  classical
  obtain ⟨g, hg, hprod⟩ := SkeinModule.exists_threadEach_eq_prod (o := o)
    (R := R) (A := A) (L.isParallelCopies_parallel fun c => if c = i then 2 else 1)
  obtain ⟨a, b, hab, hfib⟩ := Finset.card_eq_two.1 ((hg i).trans (if_pos rfl))
  let Q' : Fin (L.parallel fun c => if c = i then 2 else 1).numComponents → R[X] :=
    update (update (fun x => P (g x)) b Q) a T
  have key : (fun c => ∏ x ∈ Finset.univ.filter (fun x => g x = c), Q' x) = P := by
    funext c
    rcases eq_or_ne c i with rfl | hc
    · rw [hfib, Finset.prod_pair hab, hP]
      simp [Q', hab.symm]
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((hg c).trans (if_neg hc))
      have hgx : g x = c := by simpa using hx.ge (Finset.mem_singleton_self x)
      rw [hx, Finset.prod_singleton]
      have hga : g a = i := by simpa using hfib.ge (Finset.mem_insert_self a {b})
      have hgb : g b = i := by
        simpa using hfib.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hxa : x ≠ a := fun h => hc (by rw [← hgx, h, hga])
      have hxb : x ≠ b := fun h => hc (by rw [← hgx, h, hgb])
      simp [Q', hxa, hxb, hgx]
  rw [← key, ← hprod]
  exact hT _ Q' a (by simp [Q'])

/-- At a primitive `2(2d + 1)`-th root of unity a component coloured by a multiple of
`S_d - S_(d-1)` makes the bracket in space zero. -/
theorem Skein.SpaceBracket.spaceBracket_threadEach_colourRel_eq_zero {a : ℂˣ} {d : ℕ} (hd : 1 ≤ d)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * d + 1)))
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → ℂ[X]) (Q : ℂ[X])
    (hP : P i = (Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1)) * Q) :
    spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a L P) = 0 := by
  classical
  refine SkeinModule.apply_threadEach_mul_eq_zero (spaceBracket a) (fun K R j hR => ?_) L i P Q hP
  have hadd := SkeinModule.threadEach_update_add (o := standardOrientation 3) (A := a) K R j
    (R j) (Chebyshev.S ℂ ((d : ℤ) - 1))
  have e : R j + Chebyshev.S ℂ ((d : ℤ) - 1) = Chebyshev.S ℂ (d : ℤ) := by rw [hR, sub_add_cancel]
  have href := threadValue_colour_reflect hd ha K j R ((d : ℤ) - 1)
  rw [show 2 * (d : ℤ) - 1 - ((d : ℤ) - 1) = d by ring, ← spaceBracket_threadEach,
    ← spaceBracket_threadEach, ← e, hadd, map_add, update_eq_self] at href
  simpa using href

variable {p d : ℕ} {a : ℂˣ}

/-- At level `p = 2d + 1` the functional of a surgery presentation is zero on a threaded link with
a multiple of `S_d - S_(d-1)` on one of its components. -/
theorem SpatialFramedLink.IsPresentationFunctional.apply_threadEach_colourRel_eq_zero
    {M : ClosedOrientedManifold 3} {G : SpatialFramedLink}
    {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin G.numComponents → ℝ × ℂ → M.carrier} {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hd : p = 2 * d + 1) (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hΦ : G.IsPresentationFunctional ψ p Φ)
    (Q : ℂ[X]) (L : FramedLink (𝓡 3) M.carrier)
    (R : Fin L.numComponents → ℂ[X]) (i : Fin L.numComponents)
    (hR : R i = (Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1)) * Q) :
    Φ (SkeinModule.threadEach M.orientation a L R) = 0 := by
  obtain ⟨D, -, g', -, hoff⟩ :=
    g.exists_general_position g.isSurgeryExchange.target_tubes L
  obtain ⟨Ψ, hΨ⟩ := g'.exists_presentationFunctional hp ha ht
  obtain ⟨K, ι, hdK, hK⟩ := g'.exists_reading L hoff
  obtain rfl := hΦ.eq hp ha ht g ht g' hΨ
  have hd' : Disjoint K.image G.toFramedLink.image := G.image_toFramedLink.symm ▸ hdK
  have hR' : R = (R ∘ ι.symm) ∘ ι := funext fun j => by simp
  rw [hR', hΨ.apply_threadEach_of_band_eq g' K hd' L ι hK (R ∘ ι.symm)]
  refine mul_eq_zero_of_right _ (Skein.SpaceBracket.spaceBracket_threadEach_colourRel_eq_zero
    (by omega) (hd ▸ ha) _ (Fin.castAdd _ (ι i)) _ Q ?_)
  rw [Fin.append_left, comp_apply, ι.symm_apply_apply, hR]

/-- The pair values of a connected closed manifold are those of one functional, zero on threaded
links with a multiple of `S_d - S_(d-1)` on a component. -/
theorem ClosedOrientedManifold.exists_pairFunctional_colourRel (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (hd : p = 2 * d + 1) (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    ∃ Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ,
      (∀ (K : FramedLink (𝓡 3) M.carrier) v,
        M.IsPairValue p a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) ∧
      ∀ (Q : ℂ[X]) (L : FramedLink (𝓡 3) M.carrier) (R : Fin L.numComponents → ℂ[X]) i,
        R i = (Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1)) * Q →
          Φ (SkeinModule.threadEach M.orientation a L R) = 0 := by
  obtain ⟨D₀, S₀, h₀⟩ := M.exists_isLinkPresentedBy (FramedLink.emptyLink (𝓡 3) M.carrier)
  obtain ⟨G, τ, ψ, σ, ht, g, -⟩ := h₀.exists_presentation (a := a) hp
  obtain ⟨Φ, hΦ⟩ := g.exists_presentationFunctional hp ha ht
  exact ⟨Φ, fun K v hv => hv.eq_apply hp ha ht g hΦ,
    hΦ.apply_threadEach_colourRel_eq_zero hd hp ha ht g⟩

/-- The skein vector of a threaded link depends on the colours only modulo `S_d - S_(d-1)`. -/
theorem WeightedBordism.skeinVector_threadEach_congr
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ} {S : ExtendedSurface}
    (x : WeightedBordism ExtendedSurface.empty S)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
    (hf : ContMDiff (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o x.bordism.orientation f)
    (hd : p = 2 * d + 1) (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
    (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
      bhmvSpace.vector θ (x.withLink L hL))
    (G : FramedLink (𝓡 3) M) {P P' : Fin G.numComponents → ℂ[X]}
    (h : ∀ i, Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1) ∣ P i - P' i) :
    q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.threadEach o a G P)) =
      q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.threadEach o a G P')) := by
  classical
  suffices hs : ∀ s : Finset (Fin G.numComponents),
      q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.threadEach o a G (s.piecewise P P'))) =
        q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.threadEach o a G P')) by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    obtain ⟨Q, hQ⟩ := h i
    have hi : s.piecewise P P' i = P' i := Finset.piecewise_eq_of_notMem _ _ _ his
    have h0 := x.skeinVector_map_threadEach_eq_zero hf hfi hfo
      (T := (Chebyshev.S ℂ (d : ℤ) - Chebyshev.S ℂ ((d : ℤ) - 1)) * Q) hθ
      (fun A hA => by
        obtain ⟨Φ, h₁, h₂⟩ := A.exists_pairFunctional_colourRel hd hp ha
        exact ⟨Φ, h₁, h₂ Q⟩)
      q hq G (update (s.piecewise P P') i (P i - P' i)) i (by rw [update_self, hQ])
    rw [Finset.piecewise_insert, show P i = (P i - P' i) + P' i by ring,
      SkeinModule.threadEach_update_add, map_add, map_add, h0, zero_add, ← hi, update_eq_self, ih]

end Canon

end
