/-
Dehn surgery along a solid torus, with any gluing map and any slope.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.SlopeClass
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.TorusCurves
import Canon.Lemmas.FurtherTheory.TorusAction.LoopMatrix
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Lemmas.TopManifold.SolidTorusGluing
import Canon.Manifold3.DehnSurgeryAlong

/-!
# Dehn surgery with any gluing map

Kegel, *The Legendrian knot complement problem*, Definition 3.1, takes out a tubular neighbourhood
`νK` of a knot and glues a solid torus to the exterior by a homeomorphism `φ` of the boundary tori,
which carries the meridian to a curve `r` of any shape.  `Manifold3.IsDehnSurgeryAlong` names
the slope by two integers and the curve is the straight one.  The results are the same: they only
depend on the class `p μ + q λ` of `r` in the homology of the torus.

## Main results

* `Checks.SurgerySlopes.isDehnSurgeryAlong_iff`: the results of the surgery are the glued spaces.
-/

noncomputable section

open Set Metric Topology Function Manifold3
open BordismPresentation.Markings
open TopManifold.SolidTorusGluing (seam)

namespace Checks.SurgerySlopes

variable {M : Type*} [TopologicalSpace M] {f : Circle × ℂ → M}

omit [TopologicalSpace M] in
/-- The open tube is the image of the open unit discs. -/
theorem seam_image (f : Circle × ℂ → M) :
    seam f '' {x | ‖(x.2 : ℂ)‖ < 1} = f '' {x | ‖x.2‖ < 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, x.2), hx, rfl⟩
  · rintro ⟨x, hx : ‖x.2‖ < 1, rfl⟩
    exact ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx.le⟩), hx, rfl⟩

/-- The closed tube is embedded. -/
theorem isEmbedding_seam (hf : IsOpenEmbedding f) : IsEmbedding (seam f) :=
  hf.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

/-- The open tube is open. -/
theorem isOpen_seam_image (hf : IsOpenEmbedding f) :
    IsOpen (seam f '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
  rw [seam_image]
  exact hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

/-- The exterior of the knot. -/
abbrev Exterior (f : Circle × ℂ → M) : Type _ := ↥(seam f '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ

/-- The boundary torus of the tube, with its coordinates, in the exterior. -/
def boundaryTorus (hf : IsOpenEmbedding f) : C(Circle × Circle, Exterior f) where
  toFun x := ⟨f (x.1, x.2), by
    rw [seam_image]
    rintro ⟨y, hy : ‖y.2‖ < 1, e⟩
    rw [hf.injective e] at hy
    exact hy.ne (Circle.norm_coe x.2)⟩
  continuous_toFun := by
    have := hf.continuous
    fun_prop

/-- The boundary torus is embedded. -/
theorem isEmbedding_boundaryTorus [T2Space M] (hf : IsOpenEmbedding f) :
    IsEmbedding (boundaryTorus hf) :=
  ((boundaryTorus hf).continuous.isClosedEmbedding fun x y e => by
    have h := Prod.mk.inj (hf.injective (congrArg Subtype.val e))
    exact Prod.ext h.1 (Circle.ext h.2)).isEmbedding

/-- The boundary torus is the image of the unit circles. -/
theorem range_boundaryTorus (hf : IsOpenEmbedding f) :
    range (boundaryTorus hf) = Subtype.val ⁻¹' (seam f '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 (Circle.norm_coe x.2).le⟩),
      Circle.norm_coe x.2, rfl⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨(x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 hx⟩), Subtype.ext e⟩

/-- The exterior of a knot of a 3-manifold is a 3-manifold with the torus in its boundary. -/
theorem isTopologicalManifold_exterior (hM : TopManifold.IsTopologicalManifold 3 M)
    (hf : IsOpenEmbedding f) : TopManifold.IsTopologicalManifold 3 (Exterior f) ∧
      range (boundaryTorus hf) ⊆ TopManifold.boundary 3 (Exterior f) := by
  have := hM.t2Space
  let f' : Circle × ℂ → M := fun x => f (x.1, 2 * x.2)
  have hf' : IsOpenEmbedding f' :=
    hf.comp (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isOpenEmbedding)
  have e : seam f = seam f' ∘ solidTorusShrink := by
    funext x
    show f _ = f (x.1, 2 * ((x.2 : ℂ) / 2))
    rw [mul_div_cancel₀ _ two_ne_zero]
  rw [range_boundaryTorus]
  unfold Exterior
  rw [e]
  exact ⟨isTopologicalManifold_compl_image_comp_solidTorusShrink hM (isEmbedding_seam hf')
    (isOpen_seam_image hf'), preimage_image_comp_solidTorusShrink_subset_boundary
      (isEmbedding_seam hf') (isOpen_seam_image hf')⟩

/-- The class of the image of the meridian under a homeomorphism of the torus is primitive. -/
theorem isCoprime_of_loopClass (φ : Circle × Circle ≃ₜ Circle × Circle) {p q : ℤ}
    (hr : Torus.loopClass ((φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst) =
      ![q, p]) : IsCoprime q p := by
  obtain ⟨A, hd, hA⟩ := TorusCurves.exists_matrix φ
  have h := hr.symm.trans ((hA _).trans (congrArg _ Torus.loopClass_loopFst))
  have hq : q = A 0 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have hp : p = A 1 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  rw [Matrix.det_fin_two, ← hq, ← hp] at hd
  rcases hd with hd | hd
  exacts [⟨A 1 1, -A 0 1, by linear_combination hd⟩, ⟨-A 1 1, A 0 1, by linear_combination -hd⟩]

/-- The class of a straight curve. -/
theorem loopClass_zpow (a b : ℤ) :
    Torus.loopClass ⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩ = ![a, b] :=
  congrArg₂ (fun m n => ![m, n]) (Circle.degree_zpow a) (Circle.degree_zpow b)

/-- The space `M_K(r)` glued from the exterior and a solid torus, by a homeomorphism `φ` of the
boundary tori, is the result of the surgery whose integers are the class of the curve `r`, the
image of the meridian. -/
theorem isDehnSurgeryAlong_gluedSpace (hM : TopManifold.IsTopologicalManifold 3 M)
    (hf : IsOpenEmbedding f) (φ : Circle × Circle ≃ₜ Circle × Circle) {p q : ℤ}
    (hr : Torus.loopClass ((φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst) =
      ![q, p]) :
    IsDehnSurgeryAlong (seam f) p q
      (GluedSpace (boundaryTorus hf ∘ φ) torusToSolidTorus) := by
  have := hM.t2Space
  obtain ⟨hN, hbd⟩ := isTopologicalManifold_exterior hM hf
  have hcop := isCoprime_of_loopClass φ hr
  have hτ := isEmbedding_boundaryTorus hf
  have hφ : IsClosedEmbedding (boundaryTorus hf ∘ φ) :=
    ((boundaryTorus hf).continuous.comp φ.continuous).isClosedEmbedding
      (hτ.injective.comp φ.injective)
  have hglue := (isDehnFillingGluing_gluedSpace_of_unique (ι := Unit)
    hφ).isDehnFilling_of_subset_boundary hN fun _ => (range_comp_subset_range _ _).trans hbd
  rw [φ.surjective.range_comp] at hglue
  obtain ⟨-, hT, j, g, hj, hg, hdis, hcov, hint, hbdry, hmer⟩ := hglue.monomial_of_homotopic hτ hcop
    (δ := (φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)
    (.inl (TorusCurves.homotopic_of_loopClass_eq (hr.trans (loopClass_zpow q p).symm)))
  rw [show (⋃ i, range (g i)) = range (g ()) from iSup_unique _] at hcov
  refine ⟨isEmbedding_seam hf, isOpen_seam_image hf, hcop.symm,
    fun u => boundaryTorus hf (u ^ q, u ^ p), fun u => rfl, ?_⟩
  rw [← range_boundaryTorus hf]
  exact ⟨hN, fun _ => hT (), j, fun _ => g (), hj, fun _ => hg (),
    fun i k hik => absurd (Subsingleton.elim i k) hik, by rwa [iUnion_const], fun _ => hint (),
    fun _ => hbdry (), fun _ => hmer ()⟩

/-- **Dehn surgery with any slope and any gluing map.**  Let `f` be a tubular neighbourhood of a
knot of a 3-manifold `M` and `r` a simple closed curve of its boundary torus that is not
contractible there, of the class `p μ + q λ`.  Some homeomorphism `φ` of the boundary tori carries
the meridian to `r`, and whichever is taken, the spaces homeomorphic to the space glued along it
are the results of the surgery with the integers `p` and `q`. -/
theorem isDehnSurgeryAlong_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hf : IsOpenEmbedding f) {r : C(Circle, Circle × Circle)} (hr : Injective r)
    (hr₀ : ¬ r.Nullhomotopic) :
    (∃ φ : Circle × Circle ≃ₜ Circle × Circle, ∀ u, φ (u, 1) = r u) ∧
      ∀ φ : Circle × Circle ≃ₜ Circle × Circle, (∀ u, φ (u, 1) = r u) →
        ∀ (W : Type*) [TopologicalSpace W],
          Nonempty (GluedSpace (boundaryTorus hf ∘ φ) torusToSolidTorus ≃ₜ W) ↔
            IsDehnSurgeryAlong (seam f) (Torus.loopClass r 1) (Torus.loopClass r 0) W := by
  obtain ⟨φ₀, -, -, hφ₀, -⟩ := TorusCurves.exists_straighten hr hr₀
  refine ⟨⟨φ₀, hφ₀⟩, fun φ hφ W _ => ?_⟩
  have h := isDehnSurgeryAlong_gluedSpace hM hf φ (p := Torus.loopClass r 1)
    (q := Torus.loopClass r 0) (by
      rw [show (φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst = r from
        ContinuousMap.ext hφ]
      ext i
      fin_cases i <;> rfl)
  obtain ⟨h₁, h₂, h₃, c, hc, h⟩ := h
  refine ⟨fun ⟨e⟩ => ⟨h₁, h₂, h₃, c, hc, h.of_homeomorph_right e⟩, fun ⟨_, _, _, c', hc', h'⟩ => ?_⟩
  obtain rfl : c = c' := funext fun u => Subtype.ext ((hc u).trans (hc' u).symm)
  exact h.nonempty_homeomorph h'

end Checks.SurgerySlopes
