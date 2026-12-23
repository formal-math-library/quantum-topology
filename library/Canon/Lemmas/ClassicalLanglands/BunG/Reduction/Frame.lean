/-
Torsors with a frame are the points of the quotient of the frames.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Basic

/-!
# Framed torsors

A frame of a torsor `Spec A → Spec S` is an equivariant map of its functions from those of the
scheme of frames.  Torsors with a frame are classified, up to a unique isomorphism, by the maps
`Q → S` from the invariants `Q` of the frames.

* `RightComodule.IsAlgebraCoaction.IsTorsor.framePoint`: the point of a frame.
* `RightComodule.IsAlgebraCoaction.IsTorsor.framePoint_comp`: it is natural in the torsor.
* `HopfAlgebra.FrameRing.torsor`: the frames as a torsor over their quotient.
* `HopfAlgebra.FrameRing.exists_torsor_of_point`: every point comes from a framed torsor.
* `HopfAlgebra.FrameRing.existsUnique_framedEquiv`: framed torsors with one point are uniquely
  isomorphic.
-/

noncomputable section

open TensorProduct

universe u

namespace RightComodule.IsAlgebraCoaction.IsTorsor

open HopfAlgebra HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N n : ℕ}
  {c : Fin n → Fin n → H} {hc : FDComod.IsComatrix (k := k) c}
  {S A S' A' : Type u} [CommRing S] [Algebra k S]
  [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  [CommRing S'] [Algebra k S']
  [CommRing A'] [Algebra k A'] [Algebra S' A'] [IsScalarTower k S' A']
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}
  {P' : RightComodule k H A'} {hP' : P'.IsAlgebraCoaction}

/-- The base embeds in the functions on a torsor. -/
theorem injective_algebraMap (h : hP.IsTorsor S) : Function.Injective (algebraMap S A) :=
  have := h.faithfullyFlat
  FaithfulSMul.algebraMap_injective S A

variable (h : hP.IsTorsor S) (θ : FrameRing k N n →ₐ[k] A)
  (hθ : (FrameRing.coaction hc).IsEquivariant P θ.toLinearMap)

include h hθ in
/-- A frame maps the invariant functions into the base. -/
theorem map_mem_range_of_frame (q : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra) :
    θ q ∈ (IsScalarTower.toAlgHom k S A).range := by
  obtain ⟨s, hs⟩ := h.mem_range_algebraMap (hθ.map_mem_invariants (m := (q : FrameRing k N n)) q.2)
  exact ⟨s, hs⟩

/-- The point of the quotient of the frames given by a frame of a torsor. -/
def framePoint : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k S A) h.injective_algebraMap).symm.toAlgHom.comp
    ((θ.comp (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra.val).codRestrict _
      (h.map_mem_range_of_frame θ hθ))

/-- The point of a frame is its restriction to the invariant functions. -/
theorem algebraMap_framePoint
    (q : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra) :
    algebraMap S A (h.framePoint θ hθ q) = θ q :=
  congrArg Subtype.val ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom k S A)
    h.injective_algebraMap).apply_symm_apply ⟨θ q, h.map_mem_range_of_frame θ hθ q⟩)

/-- A point is the point of a frame when the frame restricts to it. -/
theorem framePoint_eq {φ : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S}
    (hφ : ∀ q, algebraMap S A (φ q) = θ q) : h.framePoint θ hθ = φ :=
  AlgHom.ext fun q ↦ h.injective_algebraMap ((h.algebraMap_framePoint θ hθ q).trans (hφ q).symm)

/-- Along a map of torsors over a map `f` of bases the point of a frame is composed with `f`. -/
theorem framePoint_comp (h' : hP'.IsTorsor S') (f : S →ₐ[k] S') (ι : A →ₐ[k] A')
    (hf : ∀ s, ι (algebraMap S A s) = algebraMap S' A' (f s))
    (hθ' : (FrameRing.coaction hc).IsEquivariant P' (ι.comp θ).toLinearMap) :
    h'.framePoint (ι.comp θ) hθ' = f.comp (h.framePoint θ hθ) :=
  h'.framePoint_eq _ hθ' fun q ↦ by
    rw [AlgHom.comp_apply, ← hf, h.algebraMap_framePoint, AlgHom.comp_apply]

end RightComodule.IsAlgebraCoaction.IsTorsor

namespace HopfAlgebra.FrameRing

open RightComodule RightComodule.IsAlgebraCoaction

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {S : Type u} [CommRing S] [Algebra k S]

/-- The frames as a torsor over their quotient. -/
def torsor : AffineTorsor k H (isAlgebraCoaction (N := N) hc).invariantSubalgebra where
  A := FrameRing k N n
  coaction := coaction hc
  isAlgebraCoaction := isAlgebraCoaction hc
  isTorsor := isTorsor hc hμ htop

include hμ htop in
/-- Every point of the quotient of the frames is the point of a framed torsor. -/
theorem exists_torsor_of_point
    (φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra S A) (_ : IsScalarTower k S A)
      (P : RightComodule k H A) (hP : P.IsAlgebraCoaction) (h : hP.IsTorsor S)
      (θ : FrameRing k N n →ₐ[k] A) (hθ : (coaction hc).IsEquivariant P θ.toLinearMap),
      h.framePoint θ hθ = φ := by
  let T := (torsor hc hμ htop).baseChange φ
  let f := (torsor hc hμ htop).baseChangeHom φ
  exact ⟨T.A, T.commRing, T.algebra, T.algebraBase, T.isScalarTower, T.coaction,
    T.isAlgebraCoaction, T.isTorsor, f.toAlgHom, f.isEquivariant,
    T.isTorsor.framePoint_eq _ _ fun q ↦ (f.map_algebraMap q).symm⟩

variable {A A' : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  [CommRing A'] [Algebra k A'] [Algebra S A'] [IsScalarTower k S A']
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction} (h : hP.IsTorsor S)
  {P' : RightComodule k H A'} {hP' : P'.IsAlgebraCoaction} (h' : hP'.IsTorsor S)
  (θ : FrameRing k N n →ₐ[k] A) (hθ : (coaction hc).IsEquivariant P θ.toLinearMap)
  (θ' : FrameRing k N n →ₐ[k] A') (hθ' : (coaction hc).IsEquivariant P' θ'.toLinearMap)

include hμ htop in
/-- Framed torsors with one point are isomorphic by exactly one isomorphism of torsors carrying
one frame to the other. -/
theorem existsUnique_framedEquiv (heq : h.framePoint θ hθ = h'.framePoint θ' hθ') :
    ∃! f : A ≃ₐ[S] A', P.IsEquivariant P' (f.toAlgHom.restrictScalars k).toLinearMap ∧
      ∀ x, f (θ x) = θ' x := by
  let T : AffineTorsor k H S := ⟨A, P, hP, h⟩
  let T' : AffineTorsor k H S := ⟨A', P', hP', h'⟩
  let u : (torsor hc hμ htop).Hom (h.framePoint θ hθ) T :=
    ⟨θ, hθ, fun q ↦ (h.algebraMap_framePoint θ hθ q).symm⟩
  let u' : (torsor hc hμ htop).Hom (h'.framePoint θ' hθ') T' :=
    ⟨θ', hθ', fun q ↦ (h'.algebraMap_framePoint θ' hθ' q).symm⟩
  obtain ⟨e, he, huniq⟩ := u.existsUnique_extend (χ := AlgHom.id k S)
    (fun q ↦ by rw [← heq]; rfl) u'
  let g : A →ₐ[S] A' := { e.toAlgHom.toRingHom with commutes' := e.map_algebraMap }
  refine ⟨AlgEquiv.ofBijective g (e.bijective fun _ ↦ rfl),
    ⟨e.isEquivariant, fun x ↦ DFunLike.congr_fun he x⟩, fun f hf ↦ AlgEquiv.ext fun a ↦ ?_⟩
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom
    (huniq ⟨f.toAlgHom.restrictScalars k, hf.1, fun s ↦ f.commutes s⟩
      (AlgHom.ext fun x ↦ hf.2 x))) a

end HopfAlgebra.FrameRing
