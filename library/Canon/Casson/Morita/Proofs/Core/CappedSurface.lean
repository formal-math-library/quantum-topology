/-
A bordered surface inside a given closed surface.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedMappingClasses
import Canon.Casson.Morita.Proofs.Core.Dnb.Surjective

/-!
# A closed surface as a capped surface

A closed oriented surface is a surface with one boundary circle capped by a disc.  The frame of
the bordered surface marks the closed one at any point, the stabiliser of the surface word maps
onto the mapping classes of the closed surface, and a mapping class of the bordered surface goes
to that of any diffeomorphism extending it.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_capping_of_closed`: the bordered surface.
* `FiniteTypeFoundations.MoritaCore.exists_markingClasses_of_capping`: the two groups.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)
open JohnsonKernel (Realises wordClosure)

variable {g : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- **The bordered surface.**  A closed surface is capped from a surface with one boundary
circle, of the same genus and with the orientation pulled back. -/
theorem exists_capping_of_closed (hX : Surface.IsOfType X g 0 0)
    (o : Manifold.Orientation (𝓡 2) X) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o' : Manifold.Orientation (𝓡∂ 2) S)
      (κ : QuantumRep.Capping S X 1), Surface.IsOfType S g 1 0 ∧ o'.Preserves o κ.map := by
  have := hX.connectedSpace
  obtain ⟨-, ⟨h⟩⟩ := hX.homeomorph_standard_of_isPlanarAt fun x =>
    Surface.isPlanarAt_of_isInteriorPoint (I := 𝓡 2) finrank_euclideanSpace_fin
      BoundarylessManifold.isInteriorPoint
  obtain ⟨y⟩ : Nonempty X := inferInstance
  obtain ⟨Φ, hΦ, hd⟩ := Manifold.exists_smallDiscs (p := fun _ : Fin 1 => y)
    (Function.injective_of_subsingleton _) (U := fun _ => univ)
    fun _ => ⟨isOpen_univ, mem_univ y⟩
  have hsrc := fun i => (hΦ i).1
  have hemb := fun i => Manifold.isOpenEmbedding_of_source_eq_univ (hsrc i)
  have hL : Surface.IsOfType ↥(⋃ i, Φ i '' ball 0 1)ᶜ g 1 0 := by
    refine ⟨fun i => h ∘ Φ i, ∅, fun i => h.isOpenEmbedding.comp (hemb i),
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => by simp, rfl,
      ⟨h.subtype fun x => ?_⟩⟩
    simp [h.injective.eq_iff]
  have hne : ((⋃ i, Φ i '' ball 0 1)ᶜ).Nonempty :=
    nonempty_coe_sort.1 hL.connectedSpace.toNonempty
  obtain ⟨cs, hm, hval, hder, hbd⟩ := Manifold.exists_isManifold_compl_discs hsrc hd hne
  refine ⟨↥(⋃ i, Φ i '' ball 0 1)ᶜ, inferInstance, cs, hm,
    o.comap Subtype.val (hval.of_le (by simp)) hder,
    { map := Subtype.val
      disc := fun i => Φ i
      contMDiff_map := hval
      injective_map := Subtype.val_injective
      bijective_mfderiv_map := hder
      contMDiff_disc := fun i => contMDiffOn_univ.1 (hsrc i ▸ (Φ i).contMDiffOn_toFun)
      injective_disc := fun i => (hemb i).injective
      bijective_mfderiv_disc := fun i => Manifold.bijective_mfderiv_of_source_eq_univ (hsrc i)
      disjoint := hd
      range_map := Subtype.range_coe
      image_boundary := ?_ },
    hL, Manifold.Orientation.preserves_comap o _ _ hder⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hbd x).1 hx
  · intro hz
    refine ⟨⟨z, fun hb => ?_⟩, (hbd _).2 hz, rfl⟩
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hb
    obtain ⟨j, q', hq', he⟩ := mem_iUnion.1 hz
    obtain rfl : j = i := Subsingleton.elim j i
    obtain rfl := (hemb j).injective he
    exact (mem_ball_zero_iff.1 hq).ne (mem_sphere_zero_iff_norm.1 hq')

/-- A loop moved by a map and followed by the constant path is carried by the map. -/
theorem mapOfEq_eq_cast_refl {Y : Type*} [TopologicalSpace Y] (f : C(Y, Y)) {x y : Y}
    (h : f x = y) (u : FundamentalGroup Y x) :
    mapOfEq f h u = fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl) (map f x u) := by
  subst h
  rw [mapOfEq_rfl_apply, Path.cast_rfl_rfl, fundamentalGroupMulEquivOfPath_refl]

omit [T2Space X] in
/-- The classes of the two ends of an isotopy from the identity agree. -/
theorem mk_eq_one_of_family {o : Manifold.Orientation (𝓡 2) X} {G : ℝ → X ≃ₜ X}
    (hG : ∀ t, G t ∈ Surface.diffeoGroup o (∅ : Set X))
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => G q.1 q.2) (hG0 : G 0 = 1) :
    (QuotientGroup.mk ⟨G 1, hG 1⟩ : Surface.Mod o (∅ : Set X)) = 1 :=
  (Surface.Mod.mk_eq_mk_iff (f := (1 : Surface.diffeoGroup o (∅ : Set X)))
    (g := ⟨G 1, hG 1⟩)).2 ⟨G, hG, hGs, hG0, rfl⟩ |>.symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡 2) X}
  {o' : Manifold.Orientation (𝓡∂ 2) S} {κ : QuantumRep.Capping S X 1}

/-- **The mapping classes of a capped surface.**  The frame of the bordered surface marks the
closed one at a given point; the stabiliser of the word maps onto the mapping classes of the
closed surface, and the class of a bordered diffeomorphism in the frame goes to the class of any
diffeomorphism extending it. -/
theorem exists_markingClasses_of_capping (hg : 2 ≤ g) (hX : Surface.IsOfType X g 0 0)
    (hS : Surface.IsOfType S g 1 0) (hκ : o'.Preserves o κ.map) (x₀ : X) :
    ∃ (c : C(Circle, S)) (hx : c 1 ∈ (𝓡∂ 2).boundary S)
      (hγ : ∀ t, circleLoop c t ∈ (𝓡∂ 2).boundary S)
      (E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
      (hE : E (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = Surface.surfaceRelator g)
      (η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup X x₀)
      (Φ : wordStabilizer g →* Surface.Mod o (∅ : Set X)),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧ Surjective η ∧ η.ker = wordClosure g ∧
      Surjective Φ ∧
      (∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set X),
        Φ α = QuotientGroup.mk f ∧ (f : X ≃ₜ X).Induces η (α : Aut g)) ∧
      (∀ α, Φ α = 1 ↔ ∃ w, Realises α w) ∧
      ∀ (f : Surface.diffeoGroup o' (∅ : Set S)) (F : Surface.diffeoGroup o (∅ : Set X)),
        (∀ y, κ.map ((f : S ≃ₜ S) y) = (F : X ≃ₜ X) (κ.map y)) →
        Φ (frameHom o' hx E (circleLoop c) hγ hE (QuotientGroup.mk f)) = QuotientGroup.mk F := by
  have := hS.compactSpace
  have := hX.pathConnectedSpace
  obtain ⟨c, E, hci, hcr, hιb, hE, hsurj, hker⟩ := exists_frame_of_capping κ hS
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hcr ▸ mem_range_self 1
  have hγ : ∀ t, circleLoop c t ∈ (𝓡∂ 2).boundary S := fun t => by
    rw [← hcr]
    exact ⟨_, rfl⟩
  set ι : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩
  let q : Path (ι (c 1)) x₀ := PathConnectedSpace.somePath _ _
  let η := (fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
    ((FundamentalGroup.map ι (c 1)).comp E.symm.toMonoidHom)
  have hηsurj : Surjective η := (fundamentalGroupMulEquivOfPath q).surjective.comp hsurj
  have hηker : η.ker = wordClosure g :=
    (MonoidHom.ker_mulEquiv_comp _ (fundamentalGroupMulEquivOfPath q)).trans hker
  obtain ⟨Φ, hind, hΦker, huniq⟩ := exists_markingClasses o hg hX hηsurj hηker
  have hcomp : ∀ (f : Surface.diffeoGroup o' (∅ : Set S)) (F : Surface.diffeoGroup o (∅ : Set X)),
      (∀ y, κ.map ((f : S ≃ₜ S) y) = (F : X ≃ₜ X) (κ.map y)) →
      Φ (frameHom o' hx E (circleLoop c) hγ hE (QuotientGroup.mk f)) = QuotientGroup.mk F := by
    intro f F hfF
    refine huniq _ F (induces_changeBase q ?_)
    refine Homeomorph.Induces.push (f := (f : S ≃ₜ S)) (k := ι) (fun y => (hfF y).symm)
      ⟨(Path.refl (c 1)).cast (f.2.1.2 _ hx) rfl, fun z => ?_⟩
    rw [← mapOfEq_eq_cast_refl ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 _ hx), MulEquiv.coe_toMonoidHom,
      frameHom_mk, MulEquiv.symm_apply_apply]
  refine ⟨c, hx, hγ, E, hE, η, Φ, hci, hcr, hηsurj, hηker, fun φ => ?_, hind, hΦker, hcomp⟩
  obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective φ
  have he := injective_planeDisc κ
  have hes := contMDiff_planeDisc κ
  have hed := bijective_mfderiv_planeDisc κ
  obtain ⟨G, p, hG, hGs, hG0, hp, -⟩ := Surface.exists_isotopy_tracking o
    (PathConnectedSpace.somePath ((F : X ≃ₜ X) (planeDisc κ 0)) (planeDisc κ 0))
    fun _ => BoundarylessManifold.isInteriorPoint
  have hk0 : (G 1 * (F : X ≃ₜ X)) (planeDisc κ 0) = planeDisc κ 0 := (hp 1).symm.trans p.target
  obtain ⟨P, hP, hPs, hP0, -, ε, hε, hPk⟩ :=
    exists_straightening o he hes hed (mul_mem (hG 1) F.2) hk0
  obtain ⟨Ψ, hΨ, hΨs, hΨ0, -, -, r, a, hr, -, hΨe⟩ :=
    exists_discScale o he hes hed hε one_lt_two
  let F' : Surface.diffeoGroup o (∅ : Set X) :=
    ⟨Ψ 1, hΨ 1⟩⁻¹ * (⟨P 1, hP 1⟩ * (⟨G 1, hG 1⟩ * F)) * ⟨Ψ 1, hΨ 1⟩
  have hF' : ∀ z ∈ ball (0 : ℂ) r, (F' : X ≃ₜ X) (planeDisc κ z) = planeDisc κ z := fun z hz => by
    show (Ψ 1).symm (P 1 ((G 1 * (F : X ≃ₜ X)) (Ψ 1 (planeDisc κ z)))) = _
    rw [(hΨe z hz).1, hPk _ (hΨe z hz).2, Homeomorph.symm_apply_eq, (hΨe z hz).1]
  obtain ⟨f, hf⟩ := exists_restrict hκ F'.2 (image_range_map_of_eqOn κ hr.le hF') fun b hb => by
    obtain ⟨z, hz, hzb⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hb
    rw [← hzb, hF' z (by simpa [mem_sphere_zero_iff_norm.1 hz] using hr)]
  refine ⟨_, (hcomp f F' hf).trans ?_⟩
  simp only [F', QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_eq_one_of_family hΨ hΨs hΨ0,
    mk_eq_one_of_family hP hPs hP0, mk_eq_one_of_family hG hGs hG0, inv_one, one_mul, mul_one]

end FiniteTypeFoundations.MoritaCore
