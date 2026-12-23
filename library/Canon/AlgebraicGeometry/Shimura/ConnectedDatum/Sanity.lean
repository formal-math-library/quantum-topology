import Canon.AlgebraicGeometry.Shimura.ConnectedDatum
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover.Sanity
import Canon.Lemmas.LinearAlgebraicGroup.TrivialGroupScheme
import Canon.Lemmas.AlgebraicGroup.SL2
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section

open CategoryTheory

section GmBaseChange

universe u

open AlgebraicGeometry.AffineGroupScheme.Example
  AlgebraicGeometry.AffineGroupScheme.ReductiveExample
  AlgebraicGeometry.AffineGroupScheme.TorusExample

namespace AlgebraicGeometry.AffineGroupScheme.SemisimpleExample

/-- An algebraically closed field has a unit other than `1`. -/
theorem exists_units_ne_one (F : Type u) [Field F] [IsAlgClosed F] : ∃ x : Fˣ, x ≠ 1 := by
  obtain ⟨x, hx⟩ := ((Set.finite_singleton (1 : F)).insert 0).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  exact ⟨Units.mk0 x hx.1, fun h => hx.2 (by simpa using congrArg Units.val h)⟩

variable (K : Type u) [Field K]

/-- `𝔾_{m,K̄} → (𝔾_{m,K})_K̄`, the identity of `Rˣ`. -/
def gmToBaseChange :
    multiplicativeGroup (AlgebraicClosure K) ⟶
      restrictBase (AlgebraicClosure K) (multiplicativeGroup K) where
  app _ := GrpCat.ofHom (MonoidHom.id _)
  naturality _ _ _ := rfl

/-- `(𝔾_{m,K})_K̄ → 𝔾_{m,K̄}`, the identity of `Rˣ`. -/
def gmOfBaseChange :
    restrictBase (AlgebraicClosure K) (multiplicativeGroup K) ⟶
      multiplicativeGroup (AlgebraicClosure K) where
  app _ := GrpCat.ofHom (MonoidHom.id _)
  naturality _ _ _ := rfl

/-- `𝔾_{m,K̄}` as a smooth connected normal subgroup of `(𝔾_{m,K})_K̄`. -/
def gmBaseChangeSubgroup :
    SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) (multiplicativeGroup K)) where
  group := multiplicativeGroup (AlgebraicClosure K)
  ι := gmToBaseChange K
  isClosedEmbedding := isClosedEmbedding_of_comp_eq_id _ (gmOfBaseChange K) rfl
  isSmooth := isSmooth_multiplicativeGroup _
  isConnected := isConnected_multiplicativeGroup _
  normal R := by
    have : IsMulCommutative ((restrictBase (AlgebraicClosure K) (multiplicativeGroup K)).obj R) :=
      ⟨⟨fun a b => @mul_comm (R : Type u)ˣ _ a b⟩⟩
    exact Subgroup.normal_of_isMulCommutative _

end AlgebraicGeometry.AffineGroupScheme.SemisimpleExample

end GmBaseChange

namespace ShimuraDatum.ConnectedDatumSanity

open ShimuraDatum AlgebraicGroup

section Diagram

universe u

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} (D : StructuralDiagram G)
  (R : CommAlgCat.{u} F)

/-- Exactness of (30) at `Z × G^der`: `zg = 1` exactly for the pairs `(z, z⁻¹)`,
`z ∈ Z ∩ G^der`.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
theorem ker_mulCenterDerived :
    (D.mulCenterDerived R).ker = (D.centerInfDerivedToProd R).range := by
  ext ⟨z, g⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro h
    change (z : G.obj R) * g = 1 at h
    have hg : (g : G.obj R) = (z : G.obj R)⁻¹ := eq_inv_of_mul_eq_one_right h
    have hz : (z : G.obj R) ∈ D.derivedGroup R := by
      rw [← inv_inv (z : G.obj R), ← hg]
      exact (D.derivedGroup R).inv_mem g.2
    exact ⟨⟨z, Subgroup.mem_inf.2 ⟨z.2, hz⟩⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext hg.symm)⟩
  · rintro ⟨w, hw⟩
    rw [← hw]
    exact mul_inv_cancel (w : G.obj R)

/-- Commutators lie in `G^der`: `ν(aba⁻¹b⁻¹) = 1` as `T` is commutative.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
theorem commutator_mem_derivedGroup (a b : G.obj R) :
    a * b * a⁻¹ * b⁻¹ ∈ D.derivedGroup R := by
  rw [StructuralDiagram.derivedGroup, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
    map_inv]
  exact (show ∀ x y : D.T.obj R, x * y * x⁻¹ * y⁻¹ = 1 from fun x y => by
    rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]) _ _

/-- The diagonal `G^der → G^ad` has kernel `Z ∩ G^der`.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
theorem ker_derivedToAdjoint :
    (D.derivedToAdjoint R).ker = (D.centerInfDerived R).subgroupOf (D.derivedGroup R) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, StructuralDiagram.centerInfDerived,
    Subgroup.mem_inf, ← D.isAdjointQuotient.ker_eq_center R, MonoidHom.mem_ker]
  exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩

/-- The diagonal `Z → T` has kernel `Z ∩ G^der`.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
theorem ker_centerToTorus :
    (D.centerToTorus R).ker = (D.centerInfDerived R).subgroupOf (center G R) := by
  ext z
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, StructuralDiagram.centerInfDerived,
    Subgroup.mem_inf, StructuralDiagram.derivedGroup, MonoidHom.mem_ker]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

end Diagram

attribute [local instance] ConnectedShimuraDatum.corepresentable

/-- The trivial homomorphism `h = 1 : 𝕊 → G_ℝ`. -/
def trivialHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) : DeligneHom G where
  hom :=
    { app := fun _ => GrpCat.ofHom 1
      naturality := fun _ _ f => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        (map_one ((restrictScalarsReal ⋙ G).map f).hom).symm) }

/-- The trivial group over `ℚ`, `R ↦ 1`. -/
abbrev trivQ : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group is corepresented by `ℚ`. -/
def trivQCorep : (trivQ ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ ℚ) where
  homEquiv {Y} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group is affine, corepresented by `ℚ`. -/
theorem isCorepresentable_trivQ : (trivQ ⋙ forget GrpCat).IsCorepresentable :=
  trivQCorep.isCorepresentable

/-- The trivial group is semisimple: smooth (`O(1) ≅ ℚ` and `ℚ ⊗ ℚ̄` is reduced), and
every subgroup of `1_ℚ̄` is trivial. -/
theorem isSemisimple_trivQ :
    letI := isCorepresentable_trivQ; AlgebraicGroup.IsSemisimple trivQ := by
  let _ := isCorepresentable_trivQ
  let e := CommAlgCat.algEquivOfIso trivQCorep.isoCoreprX
  refine ⟨⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType ℚ ℚ)) e, ?_⟩,
    fun N _ R => ?_⟩
  · have : Algebra.IsGeometricallyReduced ℚ ℚ := by
      rw [Algebra.isGeometricallyReduced_field_iff]
      exact isReduced_of_injective (Algebra.TensorProduct.rid ℚ ℚ (AlgebraicClosure ℚ))
        (Algebra.TensorProduct.rid ℚ ℚ (AlgebraicClosure ℚ)).injective
    exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective
  · exact (Subgroup.eq_bot_iff_forall _).2 fun _ _ => rfl

/-- An affine group over `ℚ` whose ring of functions embeds in a domain is connected
(`Spec` of a domain is irreducible). -/
theorem isConnected_of_injective {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {D : Type} [CommRing D] [IsDomain D]
    (f : (G ⋙ forget GrpCat).coreprX →+* D) (hf : Function.Injective f) :
    AlgebraicGeometry.AffineGroupScheme.IsConnected G := by
  have := hf.isDomain f
  exact IrreducibleSpace.connectedSpace _

/-- The trivial group is connected (`Spec ℚ` is a point). -/
theorem isConnected_trivQ :
    letI := isCorepresentable_trivQ; AlgebraicGeometry.AffineGroupScheme.IsConnected trivQ := by
  let _ := isCorepresentable_trivQ
  let e := CommAlgCat.algEquivOfIso trivQCorep.isoCoreprX
  exact isConnected_of_injective e.symm.toRingEquiv.toRingHom e.symm.injective

/-- Any two `h : 𝕊 → 1` agree. -/
theorem deligneHom_trivQ_eq (h : DeligneHom trivQ) : h = trivialHom trivQ := by
  cases h
  exact congrArg DeligneHom.mk
    (NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)))

/-- An affine fppf quotient `H` of the trivial group is trivial: `H(R) → H(S)` is injective for
faithfully flat `R → S`. -/
theorem subsingleton_of_quotient_trivQ (H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (π : trivQ ⟶ H)
    (hH : (H ⋙ forget GrpCat).IsCorepresentable)
    (hsurj : ∀ (R : CommAlgCat.{0} ℚ) (y : H.obj R), ∃ (S : CommAlgCat.{0} ℚ) (f : R ⟶ S),
      f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
        ∃ g : trivQ.obj S, (π.app S).hom g = (H.map f).hom y)
    (R : CommAlgCat.{0} ℚ) : Subsingleton (H.obj R) := by
  obtain ⟨A, ⟨e⟩⟩ := hH.has_corepresentation
  have key : ∀ y : H.obj R, y = 1 := by
    intro y
    obtain ⟨S, f, hf, -, g, hg⟩ := hsurj R y
    have h1 : (H.map f).hom y = (H.map f).hom 1 := by
      rw [← hg, map_one, show g = 1 from rfl, map_one]
    have hinj : Function.Injective (H.map f).hom := by
      intro a b hab
      apply e.homEquiv.symm.injective
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      apply hf.injective
      have ha := e.homEquiv_symm_comp a f
      have hb := e.homEquiv_symm_comp b f
      have : e.homEquiv.symm ((H ⋙ forget GrpCat).map f a) =
          e.homEquiv.symm ((H ⋙ forget GrpCat).map f b) := by
        simp only [Functor.comp_map]
        exact congrArg _ hab
      rw [← ha, ← hb] at this
      exact congrArg (fun k : A ⟶ S => k.hom x) this
    exact hinj h1
  exact ⟨fun y₁ y₂ => by rw [key y₁, key y₂]⟩

/-- SV1 holds for every `h : 𝕊 → 1` (`Lie(1)_ℂ = 1`). -/
theorem sv1_trivQ (h : DeligneHom trivQ) : h.SV1 :=
  fun x => ⟨x, x, x, fun _ => rfl, fun _ => rfl, fun _ => rfl, Subtype.ext rfl⟩

/-- SV2 holds for every `h : 𝕊 → 1` (`1(ℂ)` is a point). -/
theorem sv2_trivQ (h : DeligneHom trivQ) : h.SV2 (𝟙 trivQ) :=
  ⟨NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)),
    (Set.Subsingleton.image (fun _ _ _ _ => rfl) _).isCompact⟩

/-- SV3 holds for every `h : 𝕊 → 1` (every fppf quotient of `1` is trivial). -/
theorem sv3_trivQ (h : DeligneHom trivQ) : h.SV3 (𝟙 trivQ) :=
  fun H π hH hsurj _ => subsingleton_of_quotient_trivQ H π hH hsurj

/-- Degenerate witness: the trivial group with `X⁺ = {1}` (SV1–SV3 hold vacuously; `G^ad = 1` has
no `ℚ`-factor; the trivial group is semisimple).
Catalogue: nt-def-connected-shimura-datum. -/
def trivialDatum : ConnectedShimuraDatum where
  G := trivQ
  corepresentable := isCorepresentable_trivQ
  isSemisimple := isSemisimple_trivQ
  isConnected := isConnected_trivQ
  Gad := trivQ
  ad := 𝟙 trivQ
  isAdjointQuotient :=
    { corepresentable := isCorepresentable_trivQ
      ker_eq_center := fun R => Subgroup.ext fun x => by
        rw [show x = 1 from rfl]
        exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩
      locally_surjective := fun R g' => ⟨R, 𝟙 R,
        RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
        RingHom.FinitePresentation.id _, g', rfl⟩ }
  X := {trivialHom trivQ}
  exists_eq_orbit := ⟨trivialHom trivQ, Set.ext fun h =>
    ⟨fun _ => ⟨1, by
      unfold AlgebraicGroup.realIdentityComponent
      exact @mem_connectedComponent _
        (.induced (AlgebraicGroup.coordinates trivQ (.of ℚ ℝ)) inferInstance) _,
      fun _ _ => rfl⟩,
     fun _ => deligneHom_trivQ_eq h⟩⟩
  sv1 h _ := sv1_trivQ h
  sv2 h _ := sv2_trivQ h
  sv3 h _ := sv3_trivQ h

/-- Degenerate case: the trivial group with `X⁺ = {1}` is a connected Shimura datum.
Catalogue: nt-def-connected-shimura-datum. -/
theorem exists_trivial_connectedShimuraDatum :
    ∃ S : ConnectedShimuraDatum, S.G = trivQ ∧ S.Gad = trivQ :=
  ⟨trivialDatum, rfl, rfl⟩

/-- Non-instance: on a nontrivial `G^ad` the trivial `h` lies in no connected Shimura datum
(`G^ad` itself is a `ℚ`-quotient on which `h` is trivial, against SV3).
Catalogue: nt-def-connected-shimura-datum. -/
theorem trivialHom_not_mem (S : ConnectedShimuraDatum) (R : CommAlgCat.{0} ℚ)
    [Nontrivial (S.Gad.obj R)] : trivialHom S.Gad ∉ S.X := fun hmem => by
  have := S.sv3 _ hmem S.Gad (𝟙 _) S.isAdjointQuotient.corepresentable
    (fun R y => ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
      RingHom.FinitePresentation.id _, y, by simp⟩) (fun _ _ => rfl) R
  exact false_of_nontrivial_of_subsingleton (S.Gad.obj R)

/-- `X⁺` is nonempty: a conjugacy class contains its base point (conjugation by `1 ∈ G^ad(ℝ)^+`).
Catalogue: nt-def-connected-shimura-datum. -/
theorem X_nonempty (S : ConnectedShimuraDatum) : S.X.Nonempty := by
  obtain ⟨h₀, hX⟩ := S.exists_eq_orbit
  refine ⟨h₀, ?_⟩
  rw [hX]
  refine ⟨(1 : (restrictScalarsReal ⋙ S.Gad).obj (CommAlgCat.of ℝ ℝ)), ?_, fun A s => by
    simp only [map_one, one_mul, inv_one, mul_one]⟩
  unfold AlgebraicGroup.realIdentityComponent
  exact @mem_connectedComponent _
    (.induced (AlgebraicGroup.coordinates S.Gad (.of ℚ ℝ)) inferInstance) _

/-- SV2 makes the real form twisted by `C = h(i)`
compact: the coordinates of `{g ∈ G^ad(ℂ) | ḡ = C g C⁻¹}` form a compact set. (For `PGL₂` and
`h₀` this is `SO(3)`, while the untwisted `{g | ḡ = g} = PGL₂(ℝ)` is not compact: see
`not_isCompact_untwistedRealForm_pgl2Datum`.)
Catalogue: nt-def-connected-shimura-datum. -/
theorem isCompact_twistedRealForm (S : ConnectedShimuraDatum) (h : DeligneHom S.Gad)
    (hh : h ∈ S.X) :
    let C := ((restrictScalarsReal ⋙ S.Gad).map (CommAlgCat.ofHom (Algebra.ofId ℝ ℂ))).hom
      (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero))
    IsCompact (AlgebraicGeometry.AffineGroupScheme.complexCoordinates
      (restrictScalarsReal ⋙ S.Gad) '' {g | ((restrictScalarsReal ⋙ S.Gad).map
        (CommAlgCat.ofHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ))).hom g = C * g * C⁻¹}) :=
  (S.sv2 h hh).2

/-- Agreement: on `ℂ`-points, `coordinates` of `G` are the library's `complexCoordinates` of
`G_ℝ`, each regular function of `G` read on `ℝ`-algebras.
Catalogue: nt-def-connected-shimura-datum. -/
theorem complexCoordinates_eq_coordinates (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    (f : G ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℚ))
    (f' : (restrictScalarsReal ⋙ G) ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℝ))
    (hf : ∀ A x, f'.app A x = f.app (restrictScalarsReal.obj A) x)
    (g : (restrictScalarsReal ⋙ G).obj (.of ℝ ℂ)) :
    AlgebraicGeometry.AffineGroupScheme.complexCoordinates (restrictScalarsReal ⋙ G) g f' =
      AlgebraicGroup.coordinates G (restrictScalarsReal.obj (.of ℝ ℂ)) g f :=
  hf _ g

/-- Semisimplicity: in a connected Shimura datum, a smooth connected normal subgroup of `G_ℚ̄`
with commutative points is trivial.
Catalogue: nt-def-connected-shimura-datum. -/
theorem range_eq_bot_of_comm (S : ConnectedShimuraDatum)
    (N : AlgebraicGeometry.AffineGroupScheme.SmoothConnectedNormalSubgroup
      (AlgebraicGeometry.AffineGroupScheme.restrictBase (AlgebraicClosure ℚ) S.G))
    (hc : ∀ (R : CommAlgCat.{0} (AlgebraicClosure ℚ)) (a b : N.group.obj R), a * b = b * a)
    (R : CommAlgCat.{0} (AlgebraicClosure ℚ)) : (N.ι.app R).hom.range = ⊥ :=
  S.isSemisimple.2 N (AlgebraicGeometry.AffineGroupScheme.isSolvable_of_comm N.isSmooth hc) R

/-- Non-instance: the (non-semisimple) torus `𝔾_m` carries no connected Shimura datum: `𝔾_{m,ℚ̄}`
is a nontrivial commutative smooth connected normal subgroup of itself.
Catalogue: nt-def-connected-shimura-datum. -/
theorem not_exists_datum_multiplicativeGroup :
    ¬ ∃ S : ConnectedShimuraDatum,
      S.G = AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup ℚ := by
  rintro ⟨⟨G, corep, hss⟩, hG⟩
  dsimp only at hG
  subst hG
  let N := AlgebraicGeometry.AffineGroupScheme.SemisimpleExample.gmBaseChangeSubgroup ℚ
  have hbot := hss.2 N
    (AlgebraicGeometry.AffineGroupScheme.isSolvable_of_comm
      (AlgebraicGeometry.AffineGroupScheme.TorusExample.isSmooth_multiplicativeGroup _)
      fun R a b => @mul_comm (R : Type)ˣ _ a b)
    (.of _ (AlgebraicClosure ℚ))
  obtain ⟨x, hx⟩ :=
    AlgebraicGeometry.AffineGroupScheme.SemisimpleExample.exists_units_ne_one (AlgebraicClosure ℚ)
  have hmem := (MonoidHom.mem_range
    (f := (N.ι.app (.of _ (AlgebraicClosure ℚ))).hom)).mpr ⟨x, rfl⟩
  rw [hbot] at hmem
  exact hx (Subgroup.mem_bot.mp hmem)

/-- `μ₂` over `ℚ`, `R ↦ {x ∈ Rˣ | x² = 1}` (over `ℚ` the constant group `(ℤ/2)_ℚ`). -/
def mu2Q : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)

/-- On a connected `Spec A` the only idempotents of `A` are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_connected {A : Type} [CommRing A]
    [ConnectedSpace (PrimeSpectrum A)] {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hc : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  rcases _root_.isClopen_iff.mp hc with h | h
  · refine Or.inl (PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero ?_)
    rw [PrimeSpectrum.basicOpen_zero]
    exact SetLike.coe_injective h
  · refine Or.inr (PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one ?_)
    rw [PrimeSpectrum.basicOpen_one]
    exact SetLike.coe_injective h

/-- `μ₂` is not connected, whatever its corepresentation. The universal point `x` of
`μ₂` has `x² = 1`, so `(1 + x)/2` is idempotent in `O(μ₂)`; were `Spec O(μ₂)` connected, `x = ±1`
and by Yoneda every point of `μ₂` would be `±1`, against `(1, -1) ∈ μ₂(ℚ × ℚ)`. -/
theorem not_isConnected_mu2Q [(mu2Q ⋙ forget GrpCat).IsCorepresentable] :
    ¬ AlgebraicGeometry.AffineGroupScheme.IsConnected mu2Q := by
  intro hconn
  let E := (mu2Q ⋙ forget GrpCat).corepresentableBy
  let A := (mu2Q ⋙ forget GrpCat).coreprX
  have : ConnectedSpace (PrimeSpectrum A) := hconn
  let u : rootsOfUnity 2 A := E.homEquiv (𝟙 A)
  set x : A := ((u : Aˣ) : A) with hxdef
  have hx : x * x = 1 := by
    have := (mem_rootsOfUnity 2 (u : Aˣ)).1 u.2
    rw [hxdef, ← Units.val_mul, ← pow_two, this, Units.val_one]
  set c : A := algebraMap ℚ A (1 / 2)
  have hc : 2 * c = 1 := by
    rw [show (2 : A) = algebraMap ℚ A 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
  have he : IsIdempotentElem (c * (1 + x)) := by
    change c * (1 + x) * (c * (1 + x)) = c * (1 + x)
    linear_combination (1 + x) * c * hc + c ^ 2 * hx
  have hpm : x = 1 ∨ x = -1 := by
    rcases eq_zero_or_eq_one_of_connected he with h | h
    · exact Or.inr (by linear_combination 2 * h - (1 + x) * hc)
    · exact Or.inl (by linear_combination 2 * h - (1 + x) * hc)
  let v : (ℚ × ℚ)ˣ := ⟨(1, -1), (1, -1), by ext <;> norm_num, by ext <;> norm_num⟩
  have hv : v ∈ rootsOfUnity 2 (ℚ × ℚ) := by
    rw [mem_rootsOfUnity]; ext <;> simp [v]
  let p : (mu2Q ⋙ forget GrpCat).obj (CommAlgCat.of ℚ (ℚ × ℚ)) :=
    (⟨v, hv⟩ : rootsOfUnity 2 (ℚ × ℚ))
  have hp := E.homEquiv_comp (E.homEquiv.symm p) (𝟙 A)
  rw [Category.id_comp, Equiv.apply_symm_apply] at hp
  have hval := congrArg (fun q : rootsOfUnity 2 (ℚ × ℚ) => ((q : (ℚ × ℚ)ˣ) : ℚ × ℚ)) hp
  change ((1, -1) : ℚ × ℚ) = (E.homEquiv.symm p).hom x at hval
  rcases hpm with h | h
  · rw [h, map_one] at hval
    have := congrArg Prod.snd hval
    norm_num at this
  · rw [h, map_neg, map_one] at hval
    have := congrArg Prod.fst hval
    rw [Prod.fst_neg, Prod.fst_one] at this
    norm_num at this

/-- Non-instance: the disconnected group `μ₂ ≅ (ℤ/2)_ℚ` carries no connected Shimura datum.
(`μ₂` is affine, smooth and has trivial radical over `ℚ̄`, so `IsSemisimple` alone admits it,
with `G^ad = 1` and `X⁺ = {1}`; Milne's semisimple groups are connected, p. 3.)
Catalogue: nt-def-connected-shimura-datum. -/
theorem not_exists_datum_mu2 : ¬ ∃ S : ConnectedShimuraDatum, S.G = mu2Q := by
  rintro ⟨⟨G, corep, _, hconn⟩, hG⟩
  dsimp only at hG
  subst hG
  exact not_isConnected_mu2Q hconn

/-- The multiplicative group `𝔾_m` over `ℚ`, `A ↦ Aˣ`. -/
def gmQ : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of Aˣ
  map f := CommGrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_m` is corepresented by the Laurent polynomials `ℚ[T, T⁻¹]`. -/
def gmQCorep :
    (gmQ ⋙ forget CommGrpCat).CorepresentableBy (CommAlgCat.of ℚ (LaurentPolynomial ℚ)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩ : Yˣ)
      invFun := fun u => CommAlgCat.ofHom (AddMonoidAlgebra.lift ℚ Y ℤ
        ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (AddMonoidAlgebra.lift ℚ Y ℤ).apply_symm_apply f.hom]
        congr 1
        apply MonoidHom.ext_mint
        simp [AddMonoidAlgebra.lift_symm_apply]
      right_inv := fun u => by
        apply Units.ext
        show (AddMonoidAlgebra.lift ℚ Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
          (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
        have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
        rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
        rfl }
  homEquiv_comp g f := by apply Units.ext; rfl

/-- `𝔾_m` is a torus (split over `ℚ`). -/
theorem isTorus_gmQ : AlgebraicTorus.IsTorus gmQ :=
  ⟨gmQCorep.isCorepresentable, ℚ, inferInstance, inferInstance, 1, inferInstance,
    inferInstance, fun R _ _ _ _ => (MulEquiv.funUnique (Fin 1) Rˣ).symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- The quotient `𝔾_m → 𝔾_m/Z = 1`. -/
def gmQToTriv : gmQ ⋙ forget₂ CommGrpCat GrpCat ⟶ trivQ where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := rfl

/-- `𝔾_m → 1` is the adjoint quotient (`𝔾_m` is commutative, so `Z = 𝔾_m`). -/
theorem isAdjointQuotient_gmQToTriv : IsAdjointQuotient gmQToTriv where
  corepresentable := isCorepresentable_trivQ
  ker_eq_center R := by
    ext g
    refine ⟨fun _ => ⟨trivial, fun S f h _ => ?_⟩, fun _ => rfl⟩
    exact mul_comm (_ : Sˣ) (_ : Sˣ)
  locally_surjective R _ := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, 1, rfl⟩

/-- `id : 𝔾_m → 𝔾_m` is the quotient by the (trivial) derived group. -/
theorem isQuotientByDerivedGroup_gmQ :
    IsQuotientByDerivedGroup (𝟙 (gmQ ⋙ forget₂ CommGrpCat GrpCat)) := by
  refine ⟨isTorus_gmQ.1, fun T _ φ => ⟨{
      app R := CommGrpCat.ofHom (φ.app R).hom
      naturality := fun R S f => CommGrpCat.hom_ext (MonoidHom.ext
        fun x => congrArg (fun m => m.hom x) (φ.naturality f)) },
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun x => rfl)),
    fun ψ hψ => NatTrans.ext (funext fun R => CommGrpCat.hom_ext (MonoidHom.ext fun x =>
      congrArg (fun α : gmQ ⋙ forget₂ CommGrpCat GrpCat ⟶ T ⋙ forget₂ CommGrpCat GrpCat =>
        (α.app R).hom x) hψ))⟩⟩

/-- Degenerate witness (not a model): the structural diagram of the split torus `G = 𝔾_m` over
`ℚ`: `G^ad = 𝔾_m/Z = 1`, `T = G/G^der = 𝔾_m` with `ν = id`, so `G^der = 1`, `Z = 𝔾_m`, and (30)
reads `1 → 1 → 𝔾_m × 1 → 𝔾_m → 1` (Milne, *Introduction to Shimura varieties*, p. 53, prose
before (30)).
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def gmDiagram : StructuralDiagram (gmQ ⋙ forget₂ CommGrpCat GrpCat) where
  Gad := trivQ
  ad := gmQToTriv
  isAdjointQuotient := isAdjointQuotient_gmQToTriv
  T := gmQ
  toTorus := 𝟙 _
  isQuotientByDerivedGroup := isQuotientByDerivedGroup_gmQ

/-- Degenerate case (the torus `𝔾_m`): `G^der = 1` and `Z = G`, so (30) reads
`1 → 1 → 𝔾_m × 1 → 𝔾_m → 1`.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
theorem gmDiagram_derivedGroup_eq_bot_center_eq_top (R : CommAlgCat.{0} ℚ) :
    gmDiagram.derivedGroup R = ⊥ ∧ center (gmQ ⋙ forget₂ CommGrpCat GrpCat) R = ⊤ := by
  refine ⟨eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 hg, ?_⟩
  rw [← isAdjointQuotient_gmQToTriv.ker_eq_center R]
  exact eq_top_iff.2 fun g _ => MonoidHom.mem_ker.2 rfl

namespace GL2Model

open Matrix TensorProduct

/-- The Gram matrix of `2q`, `q(x, y, z) = y² + xz`. -/
def Jm (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 0, 2, 0; 1, 0, 0]

theorem Jm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (Jm R).map φ = Jm S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, map_ofNat]

/-- `SO(q)(R) ⊆ GL₃(R)`. -/
def soq (R : Type*) [CommRing R] : Subgroup (GL (Fin 3) R) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) R)ᵀ * Jm R * g = Jm R ∧
    (g : Matrix (Fin 3) (Fin 3) R).det = 1}
  mul_mem' {g h} hg hh := by
    refine ⟨?_, by simp [Units.val_mul, det_mul, hg.2, hh.2]⟩
    have e : ((g * h : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)ᵀ * Jm R * (g * h : GL _ R) =
        (h : Matrix (Fin 3) (Fin 3) R)ᵀ * ((g : Matrix (Fin 3) (Fin 3) R)ᵀ * Jm R * g) * h := by
      simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
    rw [e, hg.1, hh.1]
  one_mem' := by simp
  inv_mem' {g} hg := by
    set M : Matrix (Fin 3) (Fin 3) R := (g : Matrix (Fin 3) (Fin 3) R)
    set N : Matrix (Fin 3) (Fin 3) R := ((g⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)
    have h1 : N * M = 1 := by simp [M, N]
    have h2 : M * N = 1 := by simp [M, N]
    have e1 : Mᵀ * Jm R * M = Jm R := hg.1
    refine ⟨?_, ?_⟩
    · show Nᵀ * Jm R * N = Jm R
      calc Nᵀ * Jm R * N = Nᵀ * (Mᵀ * Jm R * M) * N := by rw [e1]
        _ = (M * N)ᵀ * Jm R * (M * N) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Jm R := by rw [h2]; simp
    · show N.det = 1
      have := congrArg det h1
      rwa [det_mul, show M.det = 1 from hg.2, mul_one, det_one] at this

/-- The matrix of `g ∈ SO(q)(R)`. -/
abbrev mat {R : Type*} [CommRing R] (g : soq R) : Matrix (Fin 3) (Fin 3) R :=
  ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)

/-- An element of `SO(q)(R)` from its matrix. -/
def soqMk {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (h1 : Mᵀ * Jm R * M = Jm R)
    (h2 : M.det = 1) : soq R :=
  ⟨⟨M, M⁻¹, M.mul_nonsing_inv (by rw [h2]; exact isUnit_one),
    M.nonsing_inv_mul (by rw [h2]; exact isUnit_one)⟩, h1, h2⟩

@[simp] theorem mat_soqMk {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (h1 h2) :
    mat (soqMk M h1 h2) = M := rfl

theorem soq_ext {R : Type*} [CommRing R] {g h : soq R} (e : mat g = mat h) : g = h :=
  Subtype.ext (Units.ext e)

@[simp] theorem mat_mul {R : Type*} [CommRing R] (g h : soq R) : mat (g * h) = mat g * mat h :=
  rfl

@[simp] theorem mat_one {R : Type*} [CommRing R] : mat (1 : soq R) = 1 := rfl

theorem mat_inv {R : Type*} [CommRing R] (g : soq R) : mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

theorem mat_mul_inv {R : Type*} [CommRing R] (g : soq R) : mat g * mat g⁻¹ = 1 := by
  rw [← mat_mul, mul_inv_cancel, mat_one]

/-- `SO(q)(φ)`, entrywise. -/
def soqMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : soq R →* soq S where
  toFun g := ⟨Units.map φ.mapMatrix.toMonoidHom g, by
    refine ⟨?_, ?_⟩
    · change ((mat g).map φ)ᵀ * Jm S * (mat g).map φ = Jm S
      rw [← Jm_map φ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, g.2.1]
    · change ((mat g).map φ).det = 1
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, g.2.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp] theorem mat_soqMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : soq R) :
    mat (soqMap φ g) = (mat g).map φ := rfl

/-- The split adjoint group `PGL₂ ≅ SO(q)` over `ℚ`, `A ↦ SO(q)(A)`. -/
def PGL2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (soq A)
  map f := GrpCat.ofHom (soqMap f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => soq_ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => soq_ext (Matrix.ext fun _ _ => rfl))

/-- `Ad [[a, b], [c, d]]` on `sl₂` in the basis `E, H, F`, `δ = (ad - bc)⁻¹`. -/
def adMat {R : Type*} [CommRing R] (a b c d δ : R) : Matrix (Fin 3) (Fin 3) R :=
  δ • !![a ^ 2, -2 * a * b, -b ^ 2; -a * c, a * d + b * c, b * d; -c ^ 2, 2 * c * d, d ^ 2]

theorem adMat_mem {R : Type*} [CommRing R] {a b c d δ : R} (hδ : δ * (a * d - b * c) = 1) :
    (adMat a b c d δ)ᵀ * Jm R * adMat a b c d δ = Jm R ∧ (adMat a b c d δ).det = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adMat, Jm, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | ring1
        | linear_combination (δ * (a * d - b * c) + 1) * hδ
        | linear_combination 2 * (δ * (a * d - b * c) + 1) * hδ
  · simp [adMat, Matrix.det_fin_three]
    linear_combination ((δ * (a * d - b * c)) ^ 2 + δ * (a * d - b * c) + 1) * hδ

theorem adMat_mul {R : Type*} [CommRing R] (a b c d δ a' b' c' d' δ' : R) :
    adMat (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') (δ * δ') =
      adMat a b c d δ * adMat a' b' c' d' δ' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `δ(g) = det(g)⁻¹`. -/
abbrev detInv {R : Type*} [CommRing R] (g : GL (Fin 2) R) : R :=
  ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det

theorem detInv_mul_det {R : Type*} [CommRing R] (g : GL (Fin 2) R) :
    detInv g * ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0) = 1 := by
  rw [← det_fin_two, detInv, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]

/-- `Ad : GL₂(R) → SO(q)(R)`. -/
def adGL (R : Type*) [CommRing R] : GL (Fin 2) R →* soq R where
  toFun g := soqMk (adMat ((g : Matrix (Fin 2) (Fin 2) R) 0 0) ((g : Matrix (Fin 2) (Fin 2) R) 0 1)
    ((g : Matrix (Fin 2) (Fin 2) R) 1 0) ((g : Matrix (Fin 2) (Fin 2) R) 1 1) (detInv g))
    (adMat_mem (detInv_mul_det g)).1 (adMat_mem (detInv_mul_det g)).2
  map_one' := soq_ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, detInv])
  map_mul' g h := soq_ext (by
    simp only [mat_soqMk, mat_mul]
    rw [← adMat_mul]
    congr 1
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [detInv]
      rw [_root_.mul_inv_rev, Units.val_mul, det_mul, mul_comm])

theorem mat_adGL {R : Type*} [CommRing R] (g : GL (Fin 2) R) :
    mat (adGL R g) = adMat ((g : Matrix (Fin 2) (Fin 2) R) 0 0) ((g : Matrix (Fin 2) (Fin 2) R) 0 1)
      ((g : Matrix (Fin 2) (Fin 2) R) 1 0) ((g : Matrix (Fin 2) (Fin 2) R) 1 1) (detInv g) := rfl

/-- `GL₂` as a group functor on commutative `ℚ`-algebras. -/
def GL2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (GL (Fin 2) A)
  map f := GrpCat.ofHom (Units.map (RingHom.mapMatrix (m := Fin 2) f.hom.toRingHom).toMonoidHom)
  map_id A := by ext x i j; rfl
  map_comp f g := by ext x i j; rfl

theorem adMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c d δ : R) :
    (adMat a b c d δ).map φ = adMat (φ a) (φ b) (φ c) (φ d) (φ δ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, map_ofNat]

theorem adGL_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : GL (Fin 2) R) :
    mat (adGL S (Units.map φ.mapMatrix.toMonoidHom g)) = (mat (adGL R g)).map φ := by
  rw [mat_adGL, mat_adGL, adMat_map]
  congr 1
  simp only [detInv]
  rw [← map_inv, Units.coe_map]
  exact (RingHom.map_det φ _).symm

/-- `Ad : GL₂ → PGL₂`, natural. -/
def adNat : GL2 ⟶ PGL2 where
  app A := GrpCat.ofHom (adGL A)
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun g =>
    soq_ext (adGL_map f.hom.toRingHom (g : GL (Fin 2) A)))

/-- `ℂ ⊗_ℝ A → M₂(A)`, `z ⊗ a ↦ [[Re z, -Im z], [Im z, Re z]] a`. -/
def complexRep (A : Type) [CommRing A] [Algebra ℝ A] :
    ℂ ⊗[ℝ] A →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A :=
  Algebra.TensorProduct.lift
    ((AlgHom.mapMatrix (Algebra.ofId ℝ A)).comp (Algebra.leftMulMatrix Complex.basisOneI))
    ((Algebra.ofId A (Matrix (Fin 2) (Fin 2) A)).restrictScalars ℝ)
    fun x y => by
      change Commute _ (algebraMap A _ y)
      exact (Algebra.commutes y _).symm

theorem complexRep_tmul (A : Type) [CommRing A] [Algebra ℝ A] (z : ℂ) (a : A) :
    complexRep A (z ⊗ₜ a) =
      (!![z.re, -z.im; z.im, z.re] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ A) *
        algebraMap A (Matrix (Fin 2) (Fin 2) A) a := by
  rw [complexRep, Algebra.TensorProduct.lift_tmul]
  simp [Algebra.leftMulMatrix_complex]
  rfl

theorem complexRep_natural {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (x : ℂ ⊗[ℝ] A) :
    complexRep B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f x) =
      RingHom.mapMatrix f.toRingHom (complexRep A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a =>
    rw [Algebra.TensorProduct.map_tmul, complexRep_tmul, complexRep_tmul, map_mul]
    congr 1
    · ext i j
      simp
    · ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `ρ : 𝕊 → GL₂,ℝ`, `a + bi ↦ [[a, -b], [b, a]]`. -/
def rhoNat : AlgebraicTorus.deligneTorus ⋙ forget₂ CommGrpCat GrpCat ⟶
    ShimuraDatum.restrictScalarsReal ⋙ GL2 where
  app A := GrpCat.ofHom (Units.map (complexRep A).toMonoidHom)
  naturality A B f := by
    ext x : 2
    exact Units.ext (complexRep_natural f.hom (Units.val (α := ℂ ⊗[ℝ] A) x))

/-- The Hodge homomorphism `h₀ = Ad ∘ ρ : 𝕊 → PGL₂,ℝ`, `a + bi ↦ Ad [[a, -b], [b, a]]`. Milne's
Example 4.5 takes `h(a + bi) = [[a, b], [-b, a]] mod ±1`; `h₀` is its conjugate by
`diag(1, -1)`, which lies in `PGL₂(ℝ)` but not in `PGL₂(ℝ)⁺`. So the orbit `Xplus` of `h₀` is the
`diag(1, -1)`-conjugate component of Milne's `X⁺` (the other connected component of the
`PGL₂(ℝ)`-conjugacy class), which is again a connected Shimura datum. -/
def h₀ : ShimuraDatum.DeligneHom PGL2 where
  hom := rhoNat ≫ Functor.whiskerLeft ShimuraDatum.restrictScalarsReal adNat

/-- The polynomial ring `ℚ[xᵢⱼ]`. -/
abbrev Pv := MvPolynomial (Fin 3 × Fin 3) ℚ

/-- The generic matrix `(xᵢⱼ)`. -/
def Xm : Matrix (Fin 3) (Fin 3) Pv := Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The ideal of `SO(q)`: `XᵀJX = J`, `det X = 1`. -/
def relI : Ideal Pv :=
  Ideal.span (Set.range (fun ij : Fin 3 × Fin 3 => (Xmᵀ * Jm Pv * Xm - Jm Pv) ij.1 ij.2) ∪
    {Xm.det - 1})

theorem mem_of_kill {Y : Type} [CommRing Y] (φ : Pv →+* Y) (h : ∀ p ∈ relI, φ p = 0) :
    (Xm.map φ)ᵀ * Jm Y * Xm.map φ = Jm Y ∧ (Xm.map φ).det = 1 := by
  refine ⟨?_, ?_⟩
  · have e : (Xmᵀ * Jm Pv * Xm - Jm Pv).map φ = 0 := by
      ext i j
      exact h _ (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
    rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, transpose_map,
      Jm_map] at e
    exact sub_eq_zero.mp e
  · have := h _ (Ideal.subset_span (Or.inr rfl))
    rw [map_sub, map_one, RingHom.map_det] at this
    exact sub_eq_zero.mp this

theorem kill_of_mem {Y : Type} [CommRing Y] [Algebra ℚ Y] (g : soq Y) :
    relI ≤ RingHom.ker (MvPolynomial.aeval (R := ℚ) fun ij => mat g ij.1 ij.2) := by
  have hX : Xm.map (MvPolynomial.aeval (R := ℚ) fun ij => mat g ij.1 ij.2).toRingHom = mat g := by
    ext i j; simp [Xm]
  refine Ideal.span_le.mpr ?_
  rintro p (⟨ij, rfl⟩ | hp)
  · have e : (Xmᵀ * Jm Pv * Xm - Jm Pv).map
        (MvPolynomial.aeval (R := ℚ) fun ij => mat g ij.1 ij.2).toRingHom = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, transpose_map, Jm_map,
        hX, g.2.1, sub_self]
    exact RingHom.mem_ker.mpr (congrFun (congrFun e ij.1) ij.2)
  · rw [Set.mem_singleton_iff.mp hp]
    have e :
        (MvPolynomial.aeval (R := ℚ) fun ij => mat g ij.1 ij.2).toRingHom (Xm.det - 1) = 0 := by
      rw [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hX, g.2.2, sub_self]
    exact RingHom.mem_ker.mpr e

theorem liftₐ_X {Y : Type} [CommRing Y] [Algebra ℚ Y] (v : Fin 3 × Fin 3 → Y) (h)
    (ij : Fin 3 × Fin 3) :
    Ideal.Quotient.liftₐ relI (MvPolynomial.aeval v) h
      (Ideal.Quotient.mk relI (MvPolynomial.X ij)) = v ij := by
  rw [Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X v ij)

/-- `PGL₂ = SO(q)` is corepresented by `ℚ[xᵢⱼ]/(XᵀJX - J, det X - 1)`. -/
def pgl2Corep : (PGL2 ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ (Pv ⧸ relI)) where
  homEquiv {Y} :=
    { toFun := fun f => (soqMk (Xm.map (f.hom.toRingHom.comp (Ideal.Quotient.mk relI)))
        (mem_of_kill _ fun p hp => by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]).1
        (mem_of_kill _ fun p hp => by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]).2 : soq Y)
      invFun := fun (g : soq Y) => CommAlgCat.ofHom (Ideal.Quotient.liftₐ relI
        (MvPolynomial.aeval fun ij => mat g ij.1 ij.2) fun p hp => kill_of_mem g hp)
      left_inv := fun f => CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _
        (MvPolynomial.algHom_ext fun ij =>
          (liftₐ_X _ (fun p hp => kill_of_mem _ hp) ij).trans rfl))
      right_inv := fun (g : soq Y) => soq_ext (Matrix.ext fun i j =>
        liftₐ_X _ (fun p hp => kill_of_mem g hp) (i, j)) }
  homEquiv_comp f k := by
    apply Subtype.ext; apply Units.ext; ext i j; rfl

theorem isCorepresentable_PGL2 : (PGL2 ⋙ forget GrpCat).IsCorepresentable :=
  pgl2Corep.isCorepresentable

theorem eq_zero_of_two_mul {R : Type*} [CommRing R] [Algebra ℚ R] {s : R} (h : 2 * s = 0) :
    s = 0 := by
  have h2 : (2 : R) = algebraMap ℚ R 2 := (map_ofNat _ 2).symm
  calc s = algebraMap ℚ R (1 / 2) * (2 * s) := by
        rw [← mul_assoc, h2, ← map_mul]; norm_num
    _ = 0 := by rw [h, mul_zero]

/-- `Ad [[1, 1], [0, 1]]`. -/
def uOne (R : Type*) [CommRing R] : soq R :=
  soqMk !![1, -2, -1; 0, 1, 1; 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_three];
        ring1)
    (by simp [Matrix.det_fin_three])

/-- `Ad [[1, 0], [1, 1]]`. -/
def lOne (R : Type*) [CommRing R] : soq R :=
  soqMk !![1, 0, 0; -1, 1, 0; -1, 2, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_three];
        ring1)
    (by simp [Matrix.det_fin_three])

/-- `Ad [[0, 1], [-1, 0]]`. -/
def wEl (R : Type*) [CommRing R] : soq R :=
  soqMk !![0, 0, -1; 0, -1, 0; -1, 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])

/-- `PGL₂ = SO(q)` has trivial (scheme-theoretic) centre. -/
theorem center_PGL2 (R : CommAlgCat.{0} ℚ) : AlgebraicGroup.center PGL2 R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  have hc : ∀ h : soq R, mat g * mat h = mat h * mat g := fun h => by
    have := hg.2 R (𝟙 R) h trivial
    rw [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] at this
    exact congrArg (fun x : soq R => mat x) this.eq
  have eU := hc (uOne R)
  have eL := hc (lOne R)
  have eW := hc (wEl R)
  have E : ∀ (M : Matrix (Fin 3) (Fin 3) R), mat g * M = M * mat g → ∀ i j,
      (mat g * M) i j = (M * mat g) i j := fun M h i j => by rw [h]
  have u10 := E _ eU 1 0
  have u11 := E _ eU 1 1
  have u22 := E _ eU 2 2
  have u01 := E _ eU 0 1
  have l12 := E _ eL 1 2
  have l00 := E _ eL 0 0
  have w00 := E _ eW 0 0
  have w01 := E _ eW 0 1
  have w02 := E _ eW 0 2
  have w10 := E _ eW 1 0
  simp [uOne, lOne, wEl, Matrix.mul_apply, Fin.sum_univ_three] at u10 u11 u22 u01 l12 l00
  simp [wEl, Matrix.mul_apply, Fin.sum_univ_three] at w00 w01 w02 w10
  have hv : mat g 2 0 = 0 := u10
  have hr : mat g 0 2 = 0 := l12
  have hw : mat g 2 1 = 0 := by linear_combination u22 + hv
  have hq : mat g 0 1 = 0 := by linear_combination -l00 - hr
  have hs : mat g 1 0 = 0 := eq_zero_of_two_mul (by linear_combination -u11 - hw)
  have hu : mat g 1 2 = 0 := by linear_combination w10 + hs
  have hpt : mat g 0 0 = mat g 1 1 := by
    have := eq_zero_of_two_mul (s := mat g 0 0 - mat g 1 1) (by linear_combination -u01 + hw)
    linear_combination this
  have hpx : mat g 0 0 = mat g 2 2 := w02
  have hJ := congrFun (congrFun g.2.1 0) 2
  have hdet := g.2.2
  simp [Jm, Matrix.mul_apply, Fin.sum_univ_three, hv, hr, hw, hq, hs, hu, ← hpt, ← hpx] at hJ
  simp [Matrix.det_fin_three, hv, hr, hw, hq, hs, hu, ← hpt, ← hpx] at hdet
  have hp : mat g 0 0 = 1 := by
    linear_combination hdet - mat g 0 0 * hJ
  apply soq_ext
  ext i j
  show mat g i j = (1 : Matrix (Fin 3) (Fin 3) R) i j
  fin_cases i <;> fin_cases j <;> simp [hv, hr, hw, hq, hs, hu, Matrix.one_apply] <;>
    first | exact hp | (rw [← hpt]; exact hp) | (rw [← hpx]; exact hp)

/-- `id : PGL₂ → PGL₂` is the adjoint quotient (`PGL₂` is adjoint: its centre is trivial). -/
theorem isAdjointQuotient_id : AlgebraicGroup.IsAdjointQuotient (𝟙 PGL2) where
  corepresentable := isCorepresentable_PGL2
  ker_eq_center R := by
    rw [center_PGL2]
    exact MonoidHom.ker_id (G := soq R)
  locally_surjective R g := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, g, rfl⟩

/-- `Ad [[1, x], [0, 1]]`. -/
def Um {R : Type*} [CommRing R] (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, -2 * x, -x ^ 2; 0, 1, x; 0, 0, 1]

/-- `Ad [[1, 0], [x, 1]]`. -/
def Lm {R : Type*} [CommRing R] (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; -x, 1, 0; -x ^ 2, 2 * x, 1]

/-- `Ad (diag (t, 1))`. -/
def Dm {R : Type*} [CommRing R] (t t' : R) : Matrix (Fin 3) (Fin 3) R :=
  !![t, 0, 0; 0, 1, 0; 0, 0, t']

def uEl {R : Type*} [CommRing R] (x : R) : soq R :=
  soqMk (Um x)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Um, Jm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
    (by simp [Um, Matrix.det_fin_three])

def lEl {R : Type*} [CommRing R] (x : R) : soq R :=
  soqMk (Lm x)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Lm, Jm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
    (by simp [Lm, Matrix.det_fin_three])

def dEl {R : Type*} [CommRing R] (t : Rˣ) : soq R :=
  soqMk (Dm (t : R) (t⁻¹ : Rˣ))
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dm, Jm, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Dm, Matrix.det_fin_three])

theorem wEl_mul_self {R : Type*} [CommRing R] : wEl R * wEl R = 1 :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [wEl, Matrix.mul_apply, Fin.sum_univ_three])

theorem wEl_inv {R : Type*} [CommRing R] : (wEl R)⁻¹ = wEl R :=
  inv_eq_of_mul_eq_one_right wEl_mul_self

theorem uEl_inv {R : Type*} [CommRing R] (x : R) : (uEl x)⁻¹ = uEl (-x) :=
  (eq_inv_of_mul_eq_one_left (soq_ext (by
    ext i j; fin_cases i <;> fin_cases j <;>
        simp [uEl, Um, Matrix.mul_apply, Fin.sum_univ_three] <;> ring))).symm

theorem lEl_inv {R : Type*} [CommRing R] (x : R) : (lEl x)⁻¹ = lEl (-x) :=
  (eq_inv_of_mul_eq_one_left (soq_ext (by
    ext i j; fin_cases i <;> fin_cases j <;>
        simp [lEl, Lm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring))).symm

theorem dEl_inv {R : Type*} [CommRing R] (t : Rˣ) : (dEl t)⁻¹ = dEl t⁻¹ :=
  (eq_inv_of_mul_eq_one_left (soq_ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dEl, Dm, Matrix.mul_apply, Fin.sum_univ_three])))
  |>.symm

section Normal
variable {R : Type*} [CommRing R] (N : Subgroup (soq R)) [N.Normal] (hW : wEl R ∈ N)
include hW

theorem dEl_sq_mem (t : Rˣ) : dEl (t ^ 2) ∈ N := by
  have h1 : dEl t * wEl R * (dEl t)⁻¹ ∈ N := ‹N.Normal›.conj_mem _ hW _
  have h2 := N.mul_mem h1 (N.inv_mem hW)
  convert h2 using 1
  rw [dEl_inv, wEl_inv]
  apply soq_ext
  ext i j; fin_cases i <;> fin_cases j <;>
      simp [dEl, Dm, wEl, Matrix.mul_apply, Fin.sum_univ_three, pow_two]

omit hW in
theorem uEl_comm (x : R) (t : Rˣ) :
    uEl x * dEl t * (uEl x)⁻¹ * (dEl t)⁻¹ = uEl ((1 - t) * x) := by
  rw [uEl_inv, dEl_inv]
  have h : (t : R) * (t⁻¹ : Rˣ) = 1 := Units.mul_inv t
  apply soq_ext
  ext i j; fin_cases i <;> fin_cases j <;>
      simp [uEl, dEl, Um, Dm, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals first | ring1 | linear_combination x * h | linear_combination (-x ^ 2) * h

/-- `2` as a unit of a `ℚ`-algebra. -/
def two {R : Type*} [CommRing R] [Algebra ℚ R] : Rˣ :=
    Units.map (algebraMap ℚ R) (Units.mk0 (2 : ℚ) two_ne_zero)

theorem uEl_mem [Algebra ℚ R] (y : R) : uEl y ∈ N := by
  have h4 := dEl_sq_mem N hW two
  have h := N.mul_mem (‹N.Normal›.conj_mem _ h4 (uEl (algebraMap ℚ R (-1 / 3) * y)))
    (N.inv_mem h4)
  rw [uEl_comm] at h
  convert h using 2
  simp only [two, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
  rw [← mul_assoc, ← map_pow, ← map_one (algebraMap ℚ R), ← map_sub, ← map_mul]
  norm_num

theorem lEl_mem [Algebra ℚ R] (y : R) : lEl y ∈ N := by
  have h := N.mul_mem (N.mul_mem hW (uEl_mem N hW (-y))) hW
  convert h using 1
  apply soq_ext
  ext i j; fin_cases i <;> fin_cases j <;>
      simp [uEl, lEl, Um, Lm, wEl, Matrix.mul_apply, Fin.sum_univ_three]

/-- The big cell: `y = L(α) D(τ) U(β)` when `y₀₀ = τ = r²`, `r` a unit. -/
theorem mem_of_corner [Algebra ℚ R] (y : soq R) (r : Rˣ) (hr : mat y 0 0 = (r : R) ^ 2) : y ∈ N :=
    by
  set τ : Rˣ := r ^ 2
  set α : R := -(mat y 1 0) * (τ⁻¹ : Rˣ)
  set β : R := -(mat y 0 1) * (τ⁻¹ : Rˣ) * (algebraMap ℚ R 2⁻¹)
  set z := lEl (-α) * y * uEl (-β)
  have hτ : (τ : R) * (τ⁻¹ : Rˣ) = 1 := Units.mul_inv τ
  have hy0 : mat y 0 0 = τ := by simp [τ, hr]
  have h2 : (2 : R) * algebraMap ℚ R 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hz : z = dEl τ := by
    have z00 : mat z 0 0 = τ := by
      simp [z, lEl, uEl, Lm, Um, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, hy0]
    have z01 : mat z 0 1 = 0 := by
      simp [z, lEl, uEl, Lm, Um, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, hy0, β]
      linear_combination (-2 * mat y 0 1 * algebraMap ℚ R 2⁻¹) * hτ - mat y 0 1 * h2
    have z10 : mat z 1 0 = 0 := by
      simp [z, lEl, uEl, Lm, Um, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, hy0, α]
    have hJ := z.2.1
    have E : ∀ i j, ((mat z)ᵀ * Jm R * mat z) i j = Jm R i j := fun i j => by
      change ((mat z)ᵀ * Jm R * mat z) i j = Jm R i j
      rw [hJ]
    have e00 := E 0 0
    have e01 := E 0 1
    have e11 := E 1 1
    have e02 := E 0 2
    have e12 := E 1 2
    have e22 := E 2 2
    simp [Jm, Matrix.mul_apply, Fin.sum_univ_three, z00, z01, z10] at e00 e01 e11 e02 e12 e22
    have hd : (mat z).det = 1 := z.2.2
    rw [Matrix.det_fin_three, z01, z10, z00] at hd
    set m := algebraMap ℚ R 2⁻¹
    set τ' : R := ((τ⁻¹ : Rˣ) : R)
    have h20 : mat z 2 0 = 0 := by
      linear_combination m * τ' * e00 - mat z 2 0 * h2 - 2 * m * mat z 2 0 * hτ
    rw [h20] at e02 hd
    have h22 : mat z 2 2 = τ' := by linear_combination τ' * e02 - mat z 2 2 * hτ
    rw [h22, e01] at hd
    have h11 : mat z 1 1 = 1 := by linear_combination hd - mat z 1 1 * hτ
    rw [h11, e01] at e12
    have h12 : mat z 1 2 = 0 := by linear_combination m * e12 - mat z 1 2 * h2
    rw [h22, h12] at e22
    have h02 : mat z 0 2 = 0 := by
      linear_combination m * τ * e22 - 2 * m * mat z 0 2 * hτ - mat z 0 2 * h2
    apply soq_ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dEl, Dm, z00, z01, z10, h20, h22, h11, h12, h02, e01, τ']
  have hy : y = lEl α * z * uEl β := by
    simp only [z, ← lEl_inv, ← uEl_inv]
    group
  rw [hy, hz]
  exact N.mul_mem (N.mul_mem (lEl_mem N hW α) (dEl_sq_mem N hW r)) (uEl_mem N hW β)

end Normal
section Extension
open Polynomial

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- The corner `(U(X) x L(X³))₀₀` of `x ∈ SO(q)(R)` over `R[X]`. -/
def cornerPoly (x : soq R) : R[X] :=
  C (mat x 0 0) + C (-2 * mat x 1 0) * X ^ 1 + C (-mat x 2 0) * X ^ 2 +
    C (-mat x 0 1) * X ^ 3 + C (2 * mat x 1 1) * X ^ 4 + C (mat x 2 1) * X ^ 5 +
    C (-mat x 0 2) * X ^ 6 + C (2 * mat x 1 2) * X ^ 7 + C (mat x 2 2) * X ^ 8

theorem cornerPoly_mem (x : soq R) : cornerPoly x ∈ nonZeroDivisors R[X] := by
  by_contra h
  obtain ⟨a, ha, hp⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp h
  have hc : ∀ k, a * (cornerPoly x).coeff k = 0 := fun k => by
    rw [← smul_eq_mul, ← Polynomial.coeff_smul, hp, Polynomial.coeff_zero]
  have cf : ∀ k, a * (cornerPoly x).coeff k = a * ((if k = 0 then mat x 0 0 else 0) +
      (if k = 1 then -2 * mat x 1 0 else 0) + (if k = 2 then -mat x 2 0 else 0) +
      (if k = 3 then -mat x 0 1 else 0) + (if k = 4 then 2 * mat x 1 1 else 0) +
      (if k = 5 then mat x 2 1 else 0) + (if k = 6 then -mat x 0 2 else 0) +
      (if k = 7 then 2 * mat x 1 2 else 0) + (if k = 8 then mat x 2 2 else 0)) := fun k => by
    simp only [cornerPoly, coeff_add, coeff_C_mul_X_pow, coeff_C]
  have g : ∀ k, a * (cornerPoly x).coeff k = 0 → _ := fun k hk => (cf k).symm.trans hk
  have e00 : a * mat x 0 0 = 0 := by simpa using g 0 (hc 0)
  have e10 : a * mat x 1 0 = 0 := eq_zero_of_two_mul (by
    have := g 1 (hc 1); norm_num at this; linear_combination this)
  have e20 : a * mat x 2 0 = 0 := by have := g 2 (hc 2); norm_num at this; simpa using this
  have e01 : a * mat x 0 1 = 0 := by have := g 3 (hc 3); norm_num at this; simpa using this
  have e11 : a * mat x 1 1 = 0 := eq_zero_of_two_mul (by
    have := g 4 (hc 4); norm_num at this; linear_combination this)
  have e21 : a * mat x 2 1 = 0 := by have := g 5 (hc 5); norm_num at this; simpa using this
  have e02 : a * mat x 0 2 = 0 := by have := g 6 (hc 6); norm_num at this; simpa using this
  have e12 : a * mat x 1 2 = 0 := eq_zero_of_two_mul (by
    have := g 7 (hc 7); norm_num at this; linear_combination this)
  have e22 : a * mat x 2 2 = 0 := by have := g 8 (hc 8); norm_num at this; simpa using this
  apply ha
  have h0 : a • mat x = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e10, e20, e01, e11, e21, e02, e12, e22]
  have h1 := congrArg (fun M => (M * mat x⁻¹) 0 0) h0
  simpa [Matrix.smul_mul, mat_mul_inv] using h1

theorem adjoinRoot_of_injective {S : Type*} [CommRing S] (c : S) :
    Function.Injective (AdjoinRoot.of (X ^ 2 - C c)) := by
  nontriviality S
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.mk_eq_zero] at ha
  by_contra h
  exact (monic_X_pow_sub_C c two_ne_zero).not_dvd_of_natDegree_lt (C_ne_zero.mpr h)
    (by rw [natDegree_C, natDegree_X_pow_sub_C]; norm_num) ha

theorem corner_eq {S : Type*} [CommRing S] (e : R[X] →+* S) (x : soq R) :
    mat (uEl (e X) * soqMap (e.comp C) x * lEl (e X ^ 3)) 0 0 = e (cornerPoly x) := by
  simp only [mat_mul, mat_soqMap, uEl, lEl, mat_soqMk]
  have h2 : e (C 2) = 2 := by rw [show (C (2 : R)) = 2 from rfl, map_ofNat]
  simp [Um, Lm, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, cornerPoly, h2]
  ring

/-- `X² - p` over `R[X][1/p]`, `p` the corner polynomial of `x`. -/
def sqrtPoly (x : soq R) : (Localization.Away (cornerPoly x))[X] :=
  X ^ 2 - C (algebraMap R[X] (Localization.Away (cornerPoly x)) (cornerPoly x))

/-- `R[X] → R[X][1/p][√p]`. -/
def extMap (x : soq R) : R[X] →+* AdjoinRoot (sqrtPoly x) :=
  (AdjoinRoot.of (sqrtPoly x)).comp (algebraMap R[X] (Localization.Away (cornerPoly x)))

theorem extMap_injective (x : soq R) : Function.Injective ((extMap x).comp C) := by
  have h1 : Function.Injective (AdjoinRoot.of (sqrtPoly x)) := by
    unfold sqrtPoly; exact adjoinRoot_of_injective _
  have h2 : Function.Injective (algebraMap R[X] (Localization.Away (cornerPoly x))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (cornerPoly_mem x))
  rw [extMap, RingHom.coe_comp, RingHom.coe_comp]
  exact (h1.comp h2).comp C_injective

theorem root_sq (x : soq R) : AdjoinRoot.root (sqrtPoly x) ^ 2 = extMap x (cornerPoly x) := by
  have := AdjoinRoot.mk_self (f := sqrtPoly x)
  conv at this => lhs; arg 2; rw [sqrtPoly]
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

theorem root_isUnit (x : soq R) : IsUnit (AdjoinRoot.root (sqrtPoly x)) := by
  have : IsUnit (extMap x (cornerPoly x)) :=
    (IsLocalization.Away.algebraMap_isUnit (cornerPoly x)).map (AdjoinRoot.of (sqrtPoly x))
  rw [← root_sq] at this
  exact (isUnit_pow_iff two_ne_zero).mp this

/-- Every `x ∈ SO(q)(R)` lies, after the injective extension `R → R[X][1/p][√p]`, in every normal
subgroup containing `Ad w`. -/
theorem ext_mem (x : soq R) (N : Subgroup (soq (AdjoinRoot (sqrtPoly x)))) [N.Normal]
    (hW : wEl _ ∈ N) : soqMap ((extMap x).comp C) x ∈ N := by
  set y := uEl (extMap x X) * soqMap ((extMap x).comp C) x * lEl (extMap x X ^ 3)
  have hy : mat y 0 0 = ((root_isUnit x).unit : AdjoinRoot (sqrtPoly x)) ^ 2 := by
    rw [IsUnit.unit_spec, root_sq]
    exact corner_eq _ x
  have hyN := mem_of_corner N hW y (root_isUnit x).unit hy
  have e : soqMap ((extMap x).comp C) x = (uEl (extMap x X))⁻¹ * y * (lEl (extMap x X ^ 3))⁻¹ := by
    simp only [y]; group
  rw [e]
  exact N.mul_mem (N.mul_mem (N.inv_mem (uEl_mem N hW _)) hyN) (N.inv_mem (lEl_mem N hW _))

end Extension

open ShimuraDatum TensorProduct

/-- The `PGL₂(ℝ)⁺`-conjugacy class of `h₀`: the `diag(1, -1)`-conjugate component of Milne's `X⁺`
(Example 4.5), i.e. the other connected component of the `PGL₂(ℝ)`-class (see `h₀`). -/
def Xplus : Set (DeligneHom PGL2) :=
  {h | ∃ g ∈ AlgebraicGroup.realIdentityComponent PGL2, ∀ (A : CommAlgCat.{0} ℝ) s,
    (h.hom.app A).hom s =
      ((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g *
        (h₀.hom.app A).hom s *
          (((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g)⁻¹}

theorem wEl_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : soqMap φ (wEl R) = wEl S :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [wEl])

/-- `i ⊗ 1 ∈ 𝕊(ℝ)`. -/
def iUnit : (ℂ ⊗[ℝ] ℝ)ˣ :=
  ⟨Complex.I ⊗ₜ 1, (-Complex.I) ⊗ₜ 1, by simp [Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.one_def],
    by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]⟩

theorem h₀_iUnit : (h₀.hom.app (CommAlgCat.of ℝ ℝ)).hom iUnit = wEl ℝ := by
  have hc : complexRep ℝ (Complex.I ⊗ₜ 1) = !![0, -1; 1, 0] := by
    rw [complexRep_tmul]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hc' : complexRep ℝ ((-Complex.I) ⊗ₜ 1) = !![0, 1; -1, 0] := by
    rw [complexRep_tmul]; ext i j; fin_cases i <;> fin_cases j <;> simp
  apply soq_ext
  change mat (adGL ℝ (Units.map (complexRep ℝ).toMonoidHom iUnit)) = _
  rw [mat_adGL]
  have e1 : ((Units.map (complexRep ℝ).toMonoidHom iUnit : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := hc
  have e2 : detInv (Units.map (complexRep ℝ).toMonoidHom iUnit) = 1 := by
    rw [detInv, ← map_inv]
    change (complexRep ℝ ((-Complex.I) ⊗ₜ 1)).det = 1
    rw [hc', Matrix.det_fin_two]; simp
  rw [e1, e2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, wEl]

theorem map_injective {H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    (hH : (H ⋙ forget GrpCat).IsCorepresentable)
    {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) (hf : Function.Injective f.hom) :
    Function.Injective (H.map f).hom := by
  obtain ⟨C, ⟨e⟩⟩ := hH.has_corepresentation
  intro a b hab
  apply e.homEquiv.symm.injective
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply hf
  have ha := e.homEquiv_symm_comp a f
  have hb := e.homEquiv_symm_comp b f
  have : e.homEquiv.symm ((H ⋙ forget GrpCat).map f a) =
      e.homEquiv.symm ((H ⋙ forget GrpCat).map f b) := by
    simp only [Functor.comp_map]
    exact congrArg _ hab
  rw [← ha, ← hb] at this
  exact congrArg (fun k : C ⟶ B => k.hom x) this

theorem sv3_Xplus : ∀ h ∈ Xplus, ∀ (H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (π : PGL2 ⟶ H),
    (H ⋙ forget GrpCat).IsCorepresentable →
    (∀ (R : CommAlgCat.{0} ℚ) (y : H.obj R), ∃ (S : CommAlgCat.{0} ℚ) (f : R ⟶ S),
      f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
        ∃ g : PGL2.obj S, (π.app S).hom g = (H.map f).hom y) →
    (∀ (R : CommAlgCat.{0} ℝ) s, (π.app _).hom ((h.hom.app R).hom s) = 1) →
    ∀ R, Subsingleton (H.obj R) := by
  rintro h ⟨g, -, hg⟩ H π hH hsurj hkill
  have nat : ∀ {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) (z : PGL2.obj A),
      (π.app B).hom ((PGL2.map f).hom z) = (H.map f).hom ((π.app A).hom z) := fun f z =>
    congrArg (fun m => m.hom z) (π.naturality f)
  have hR : (π.app (restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ))).hom (wEl ℝ) = 1 := by
    have := hkill (CommAlgCat.of ℝ ℝ) iUnit
    rw [hg (CommAlgCat.of ℝ ℝ) iUnit, map_mul, map_mul, map_inv] at this
    erw [h₀_iUnit] at this
    simpa using this
  have hQ : (π.app (CommAlgCat.of ℚ ℚ)).hom (wEl ℚ) = 1 := by
    let j : CommAlgCat.of ℚ ℚ ⟶ restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ) :=
      CommAlgCat.ofHom (Algebra.ofId ℚ _)
    apply map_injective hH j (RingHom.injective (algebraMap ℚ ℝ))
    rw [map_one]
    exact (nat j _).symm.trans ((congrArg _ (wEl_map _)).trans hR)
  have hW : ∀ R : CommAlgCat.{0} ℚ, (π.app R).hom (wEl R) = 1 := fun R => by
    have := nat (CommAlgCat.ofHom (Algebra.ofId ℚ R)) (wEl ℚ)
    rw [hQ, map_one] at this
    exact (congrArg _ (wEl_map _).symm).trans this
  have hall : ∀ (R : CommAlgCat.{0} ℚ) (x : PGL2.obj R), (π.app R).hom x = 1 := fun R x => by
    let K := CommAlgCat.of ℚ (AdjoinRoot (sqrtPoly (R := R) x))
    let f : R ⟶ K := CommAlgCat.ofHom ((extMap x).comp Polynomial.C).toRatAlgHom
    apply map_injective hH f (extMap_injective x)
    rw [map_one]
    exact (nat f x).symm.trans (MonoidHom.mem_ker.mp
      (@ext_mem _ _ _ x (π.app K).hom.ker (MonoidHom.normal_ker _) (hW K)))
  intro R
  refine ⟨fun y₁ y₂ => ?_⟩
  have key : ∀ y : H.obj R, y = 1 := fun y => by
    obtain ⟨S, f, hf, -, z, hz⟩ := hsurj R y
    apply map_injective hH f hf.injective
    rw [← hz, hall, map_one]
  rw [key y₁, key y₂]

open ShimuraDatum

/-- A polynomial presenting the regular function `f` on `PGL₂`. -/
def regPoly (f : PGL2 ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℚ)) : Pv :=
  (Ideal.Quotient.mk_surjective (f.app (CommAlgCat.of ℚ (Pv ⧸ relI))
    (pgl2Corep.homEquiv (𝟙 _)))).choose

/-- The coordinates of a complex `3 × 3` matrix. -/
def coordOf (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (PGL2 ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℚ)) → ℂ :=
  fun f => MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2) (regPoly f)

theorem continuous_coordOf : Continuous coordOf := by
  refine continuous_pi fun f => ?_
  simp only [coordOf, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun ij => (continuous_id.matrix_elem ij.1 ij.2))

theorem coordinates_eq (k : PGL2.obj (CommAlgCat.of ℚ ℂ)) :
    AlgebraicGroup.coordinates PGL2 (CommAlgCat.of ℚ ℂ) k = coordOf (mat k) := by
  funext f
  set φ := pgl2Corep.homEquiv.symm k
  have hk : k = pgl2Corep.homEquiv (𝟙 _ ≫ φ) := by
    rw [Category.id_comp, Equiv.apply_symm_apply]
  have hu := (Ideal.Quotient.mk_surjective (f.app (CommAlgCat.of ℚ (Pv ⧸ relI))
    (pgl2Corep.homEquiv (𝟙 _)))).choose_spec
  have nat := ConcreteCategory.congr_hom (f.naturality φ) (pgl2Corep.homEquiv (𝟙 _))
  change f.app _ k = _
  conv_lhs => rw [hk, pgl2Corep.homEquiv_comp]
  refine nat.trans ?_
  change φ.hom (f.app _ (pgl2Corep.homEquiv (𝟙 _))) = _
  rw [← hu]
  exact Ideal.Quotient.lift_mk _ _ _

/-- The matrices of the compact form `{k | W k̄ W⁻¹ = k}` of `SO(q)(ℂ)`. -/
def compactForm : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {M | Mᵀ * Jm ℂ * M = Jm ℂ ∧ M.det = 1 ∧ mat (wEl ℂ) * M.map (starRingEnd ℂ) * mat (wEl ℂ) = M}

theorem isClosed_compactForm : IsClosed compactForm := by
  have c1 : IsClosed {M : Matrix (Fin 3) (Fin 3) ℂ | Mᵀ * Jm ℂ * M = Jm ℂ} :=
    isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id) continuous_const
  have c2 : IsClosed {M : Matrix (Fin 3) (Fin 3) ℂ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have c3 : IsClosed {M : Matrix (Fin 3) (Fin 3) ℂ |
      mat (wEl ℂ) * M.map (starRingEnd ℂ) * mat (wEl ℂ) = M} :=
    isClosed_eq ((continuous_const.matrix_mul
      (continuous_id.matrix_map Complex.continuous_conj)).matrix_mul
      continuous_const) continuous_id
  exact c1.inter (c2.inter c3)

theorem norm_le_of_compactForm {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M ∈ compactForm) (i j : Fin 3) :
    ‖M i j‖ ≤ 2 := by
  obtain ⟨hJ, -, hW⟩ := hM
  set Wm := mat (wEl ℂ)
  have hWW : Wm * Wm = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Wm, wEl, Matrix.mul_apply, Fin.sum_univ_three]
  have hWt : Wmᵀ = Wm := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Wm, wEl]
  have hbar : M.map (starRingEnd ℂ) = Wm * M * Wm := by
    calc M.map (starRingEnd ℂ) = (Wm * Wm) * M.map (starRingEnd ℂ) * (Wm * Wm) := by
          rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = Wm * (Wm * M.map (starRingEnd ℂ) * Wm) * Wm := by simp only [Matrix.mul_assoc]
      _ = Wm * M * Wm := by rw [hW]
  have key : (M.map (starRingEnd ℂ))ᵀ * (Wm * Jm ℂ) * M = Wm * Jm ℂ := by
    rw [hbar, transpose_mul, transpose_mul, hWt]
    calc Wm * (Mᵀ * Wm) * (Wm * Jm ℂ) * M = Wm * (Mᵀ * (Wm * Wm) * Jm ℂ * M) := by
          simp only [Matrix.mul_assoc]
      _ = Wm * Jm ℂ := by rw [hWW, Matrix.mul_one, hJ]
  have col : ∀ j,
      Complex.normSq (M 0 j) + 2 * Complex.normSq (M 1 j) + Complex.normSq (M 2 j) ≤ 2 := by
    intro j
    have e := congrFun (congrFun key j) j
    have e' : ((Complex.normSq (M 0 j) + 2 *
        Complex.normSq (M 1 j) + Complex.normSq (M 2 j) : ℝ) : ℂ) =
        -(Wm * Jm ℂ) j j := by
      rw [← e]
      simp [Wm, wEl, Jm, Matrix.mul_apply, Fin.sum_univ_three, Complex.normSq_eq_conj_mul_self]
      ring
    have hd : ∃ r : ℝ, r ≤ 2 ∧ -(Wm * Jm ℂ) j j = (r : ℂ) := by
      fin_cases j
      · exact ⟨1, by norm_num, by simp [Wm, wEl, Jm, Matrix.mul_apply, Fin.sum_univ_three]⟩
      · exact ⟨2, le_rfl, by simp [Wm, wEl, Jm, Matrix.mul_apply, Fin.sum_univ_three]⟩
      · exact ⟨1, by norm_num, by simp [Wm, wEl, Jm, Matrix.mul_apply, Fin.sum_univ_three]⟩
    obtain ⟨r, hr, hr'⟩ := hd
    rw [hr'] at e'
    exact (Complex.ofReal_injective e').le.trans hr
  have h0 := Complex.normSq_nonneg (M 0 j)
  have h1 := Complex.normSq_nonneg (M 1 j)
  have h2 := Complex.normSq_nonneg (M 2 j)
  have hc := col j
  have hsq : ‖M i j‖ ^ 2 ≤ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    fin_cases i <;> simp <;> linarith
  nlinarith [norm_nonneg (M i j)]

theorem isCompact_compactForm : IsCompact compactForm := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 =>
      Set.pi Set.univ fun _ : Fin 3 => Metric.closedBall (0 : ℂ) 2) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 2
  refine hbox.of_isClosed_subset isClosed_compactForm fun M hM => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => norm_le_of_compactForm hM i j

/-- `g ∈ PGL₂(ℝ)` as a point of `SO(q)(ℝ)` (through `ℝ → ℝ`). -/
def realPt (g : PGL2.obj (CommAlgCat.of ℚ ℝ)) : soq ℝ :=
  ((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ ℝ))).hom g

theorem toFun_I {h : DeligneHom PGL2} {g : PGL2.obj (CommAlgCat.of ℚ ℝ)}
    (hg : ∀ (A : CommAlgCat.{0} ℝ) s, (h.hom.app A).hom s =
      ((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g *
        (h₀.hom.app A).hom s *
          (((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g)⁻¹) :
    h.toFun (Units.mk0 Complex.I Complex.I_ne_zero) =
      (realPt g * wEl ℝ * (realPt g)⁻¹ : soq ℝ) := by
  have hi : Units.map (Algebra.TensorProduct.rid ℝ ℝ ℂ).symm.toMonoidHom
      (Units.mk0 Complex.I Complex.I_ne_zero) = iUnit := Units.ext (by simp [iUnit])
  change (h.hom.app (CommAlgCat.of ℝ ℝ)).hom (Units.map _ _) = _
  rw [hi, hg (CommAlgCat.of ℝ ℝ) iUnit]
  erw [h₀_iUnit]
  rfl

theorem sv2_Xplus : ∀ h ∈ Xplus,
    (∀ (A : CommAlgCat.{0} ℝ) y, Commute (((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom
      (Algebra.ofId ℝ A))).hom (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)) ^ 2) y) ∧
    IsCompact (AlgebraicGroup.coordinates PGL2 (.of ℚ ℂ) ''
      {g | (PGL2.map (CommAlgCat.ofHom Complex.ofRealHom.toRatAlgHom)).hom
          (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)) *
        (PGL2.map (CommAlgCat.ofHom (starRingEnd ℂ).toRatAlgHom)).hom g *
          ((PGL2.map (CommAlgCat.ofHom Complex.ofRealHom.toRatAlgHom)).hom
            (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)))⁻¹ = g}) := by
  rintro h ⟨g, -, hg⟩
  have hto := toFun_I hg
  set g' := realPt g
  have hsq : (g' * wEl ℝ * g'⁻¹) ^ 2 = 1 := by
    rw [pow_two, show g' * wEl ℝ * g'⁻¹ * (g' * wEl ℝ * g'⁻¹) = g' * (wEl ℝ * wEl ℝ) * g'⁻¹ by
      group, wEl_mul_self, mul_one, mul_inv_cancel]
  refine ⟨fun A y => ?_, ?_⟩
  · have h1 : h.toFun (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 = 1 := by rw [hto]; exact hsq
    have e : ((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom
        (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)) ^ 2 = 1 :=
      ((map_pow _ _ _).symm.trans (congrArg _ h1)).trans (map_one _)
    rw [e]
    exact Commute.one_left y
  set G : soq ℂ := soqMap Complex.ofRealHom g'
  have hC : (PGL2.map (CommAlgCat.ofHom Complex.ofRealHom.toRatAlgHom)).hom
      (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)) = G * wEl ℂ * G⁻¹ := by
    rw [hto]
    change soqMap Complex.ofRealHom _ = _
    rw [map_mul, map_mul, map_inv, wEl_map]
  have hGc : soqMap (starRingEnd ℂ) G = G :=
    soq_ext (by ext a b; simp [G])
  have hWi : (wEl ℂ)⁻¹ = wEl ℂ := wEl_inv
  have hWW : wEl ℂ * wEl ℂ = 1 := wEl_mul_self
  have key : AlgebraicGroup.coordinates PGL2 (.of ℚ ℂ) ''
      {k | (PGL2.map (CommAlgCat.ofHom Complex.ofRealHom.toRatAlgHom)).hom
          (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)) *
        (PGL2.map (CommAlgCat.ofHom (starRingEnd ℂ).toRatAlgHom)).hom k *
          ((PGL2.map (CommAlgCat.ofHom Complex.ofRealHom.toRatAlgHom)).hom
            (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero)))⁻¹ = k} =
      (coordOf ∘ fun M => mat G * M * mat G⁻¹) '' compactForm := by
    rw [hC]
    ext z
    constructor
    · rintro ⟨(k : soq ℂ), hk, rfl⟩
      change G * wEl ℂ * G⁻¹ * soqMap (starRingEnd ℂ) k * (G * wEl ℂ * G⁻¹)⁻¹ = k at hk
      have hck : soqMap (starRingEnd ℂ) k = (G * wEl ℂ * G⁻¹)⁻¹ * k * (G * wEl ℂ * G⁻¹) := by
        calc soqMap (starRingEnd ℂ) k = (G * wEl ℂ * G⁻¹)⁻¹ * (G * wEl ℂ * G⁻¹ *
            soqMap (starRingEnd ℂ) k * (G * wEl ℂ * G⁻¹)⁻¹) * (G * wEl ℂ * G⁻¹) := by group
          _ = _ := by rw [hk]
      refine ⟨mat (G⁻¹ * k * G), ⟨(G⁻¹ * k * G).2.1, (G⁻¹ * k * G).2.2, ?_⟩, ?_⟩
      · rw [← mat_soqMap, ← mat_mul, ← mat_mul]
        congr 1
        rw [map_mul, map_mul, map_inv, hGc, hck]
        calc wEl ℂ * (G⁻¹ * ((G * wEl ℂ * G⁻¹)⁻¹ * k * (G * wEl ℂ * G⁻¹)) * G) * wEl ℂ =
            (wEl ℂ * (wEl ℂ)⁻¹) * (G⁻¹ * k * G) * (wEl ℂ * wEl ℂ) := by group
          _ = G⁻¹ * k * G := by rw [mul_inv_cancel, hWW]; group
      · refine Eq.trans ?_ (coordinates_eq k).symm
        simp only [Function.comp_apply]
        congr 1
        rw [← mat_mul, ← mat_mul]
        congr 1
        group
    · rintro ⟨M, ⟨h1, h2, h3⟩, rfl⟩
      set k₀ := soqMk M h1 h2
      have hk₀ : soqMap (starRingEnd ℂ) k₀ = wEl ℂ * k₀ * wEl ℂ := by
        have e : wEl ℂ * soqMap (starRingEnd ℂ) k₀ * wEl ℂ = k₀ := soq_ext h3
        calc soqMap (starRingEnd ℂ) k₀ = (wEl ℂ * wEl ℂ) * soqMap (starRingEnd ℂ) k₀ *
            (wEl ℂ * wEl ℂ) := by rw [hWW]; group
          _ = wEl ℂ * (wEl ℂ * soqMap (starRingEnd ℂ) k₀ * wEl ℂ) * wEl ℂ := by group
          _ = wEl ℂ * k₀ * wEl ℂ := by rw [e]
      refine ⟨G * k₀ * G⁻¹, ?_, ?_⟩
      · change G * wEl ℂ * G⁻¹ * soqMap (starRingEnd ℂ) (G * k₀ * G⁻¹) * (G * wEl ℂ * G⁻¹)⁻¹ =
          G * k₀ * G⁻¹
        rw [map_mul, map_mul, map_inv, hGc, hk₀]
        calc G * wEl ℂ * G⁻¹ * (G * (wEl ℂ * k₀ * wEl ℂ) * G⁻¹) * (G * wEl ℂ * G⁻¹)⁻¹ =
            G * (wEl ℂ * wEl ℂ) * k₀ * (wEl ℂ * (wEl ℂ)⁻¹) * G⁻¹ := by group
          _ = G * k₀ * G⁻¹ := by rw [hWW, mul_inv_cancel]; group
      · refine (coordinates_eq _).trans ?_
        simp only [Function.comp_apply, mat_mul, mat_soqMk, k₀]
  rw [key]
  exact isCompact_compactForm.image (continuous_coordOf.comp
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))

open TensorProduct

section Decomp
variable {R : Type*} [CommRing R]

theorem uEl_map {S : Type*} [CommRing S] (φ : R →+* S) (x : R) : soqMap φ (uEl x) = uEl (φ x) :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [uEl, Um, map_ofNat])

theorem lEl_map {S : Type*} [CommRing S] (φ : R →+* S) (x : R) : soqMap φ (lEl x) = lEl (φ x) :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [lEl, Lm, map_ofNat])

theorem dEl_map {S : Type*} [CommRing S] (φ : R →+* S) (t : Rˣ) :
    soqMap φ (dEl t) = dEl (Units.map (φ : R →* S) t) :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [dEl, Dm])

theorem dEl_conj_uEl (t : Rˣ) (x : R) : dEl t * uEl x * (dEl t)⁻¹ = uEl (t * x) := by
  rw [dEl_inv]
  have h : (t : R) * (t⁻¹ : Rˣ) = 1 := Units.mul_inv t
  apply soq_ext
  ext i j; fin_cases i <;> fin_cases j <;>
      simp [uEl, dEl, Um, Dm, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals first | ring1 | linear_combination h

theorem dEl_conj_lEl (t : Rˣ) (x : R) : dEl t * lEl x * (dEl t)⁻¹ = lEl ((t⁻¹ : Rˣ) * x) := by
  rw [dEl_inv]
  have h : (t : R) * (t⁻¹ : Rˣ) = 1 := Units.mul_inv t
  apply soq_ext
  ext i j; fin_cases i <;> fin_cases j <;>
      simp [lEl, dEl, Lm, Dm, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals first | ring1 | linear_combination h

theorem dEl_comm (s t : Rˣ) : dEl s * dEl t = dEl t * dEl s :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [dEl, Dm, Matrix.mul_apply, Fin.sum_univ_three, mul_comm])

theorem uEl_zero : uEl (0 : R) = 1 := soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [uEl, Um])
theorem lEl_zero : lEl (0 : R) = 1 := soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [lEl, Lm])
theorem dEl_one : dEl (1 : Rˣ) = 1 := soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [dEl, Dm])

variable [Algebra ℚ R]

/-- The big cell as a decomposition: `y = L(α) D(τ) U(β)` when `y₀₀ = τ` is a unit. -/
theorem corner_decomp (y : soq R) (τ : Rˣ) (hy0 : mat y 0 0 = τ) :
    y = lEl (-(mat y 1 0) * (τ⁻¹ : Rˣ)) * dEl τ *
      uEl (-(mat y 0 1) * (τ⁻¹ : Rˣ) * (algebraMap ℚ R 2⁻¹)) := by
  set α : R := -(mat y 1 0) * (τ⁻¹ : Rˣ)
  set β : R := -(mat y 0 1) * (τ⁻¹ : Rˣ) * (algebraMap ℚ R 2⁻¹)
  set z := lEl (-α) * y * uEl (-β)
  have hτ : (τ : R) * (τ⁻¹ : Rˣ) = 1 := Units.mul_inv τ
  have h2 : (2 : R) * algebraMap ℚ R 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hz : z = dEl τ := by
    have z00 : mat z 0 0 = τ := by
      simp [z, lEl, uEl, Lm, Um, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, hy0]
    have z01 : mat z 0 1 = 0 := by
      simp [z, lEl, uEl, Lm, Um, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, hy0, β]
      linear_combination (-2 * mat y 0 1 * algebraMap ℚ R 2⁻¹) * hτ - mat y 0 1 * h2
    have z10 : mat z 1 0 = 0 := by
      simp [z, lEl, uEl, Lm, Um, Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul, hy0, α]
    have hJ := z.2.1
    have E : ∀ i j, ((mat z)ᵀ * Jm R * mat z) i j = Jm R i j := fun i j => by
      change ((mat z)ᵀ * Jm R * mat z) i j = Jm R i j
      rw [hJ]
    have e00 := E 0 0
    have e01 := E 0 1
    have e11 := E 1 1
    have e02 := E 0 2
    have e12 := E 1 2
    have e22 := E 2 2
    simp [Jm, Matrix.mul_apply, Fin.sum_univ_three, z00, z01, z10] at e00 e01 e11 e02 e12 e22
    have hd : (mat z).det = 1 := z.2.2
    rw [Matrix.det_fin_three, z01, z10, z00] at hd
    set m := algebraMap ℚ R 2⁻¹
    set τ' : R := ((τ⁻¹ : Rˣ) : R)
    have h20 : mat z 2 0 = 0 := by
      linear_combination m * τ' * e00 - mat z 2 0 * h2 - 2 * m * mat z 2 0 * hτ
    rw [h20] at e02 hd
    have h22 : mat z 2 2 = τ' := by linear_combination τ' * e02 - mat z 2 2 * hτ
    rw [h22, e01] at hd
    have h11 : mat z 1 1 = 1 := by linear_combination hd - mat z 1 1 * hτ
    rw [h11, e01] at e12
    have h12 : mat z 1 2 = 0 := by linear_combination m * e12 - mat z 1 2 * h2
    rw [h22, h12] at e22
    have h02 : mat z 0 2 = 0 := by
      linear_combination m * τ * e22 - 2 * m * mat z 0 2 * hτ - mat z 0 2 * h2
    apply soq_ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dEl, Dm, z00, z01, z10, h20, h22, h11, h12, h02, e01, τ']
  calc y = lEl α * z * uEl β := by simp only [z, ← lEl_inv, ← uEl_inv]; group
    _ = lEl α * dEl τ * uEl β := by rw [hz]

end Decomp

/-- The eigenbasis `[[1, 1], [i, -i]]` of `ρ(𝕊(ℂ))` on `ℂ²`. -/
def Pm : GL (Fin 2) ℂ :=
  ⟨!![1, 1; Complex.I, -Complex.I], !![1 / 2, -Complex.I / 2; 1 / 2, Complex.I / 2],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring⟩

/-- `diag (t₂, t₁)`. -/
def Dg (t : ℂˣ × ℂˣ) : GL (Fin 2) ℂ :=
  ⟨!![(t.2 : ℂ), 0; 0, t.1], !![((t.2⁻¹ : ℂˣ) : ℂ), 0; 0, ((t.1⁻¹ : ℂˣ) : ℂ)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

theorem complexSplitting_symm (t : ℂˣ × ℂˣ) : complexSplitting.symm ((t.1 : ℂ), (t.2 : ℂ)) =
    (1 : ℂ) ⊗ₜ (((t.1 : ℂ) + t.2) / 2) + Complex.I ⊗ₜ (-Complex.I * ((t.1 : ℂ) - t.2) / 2) := by
  rw [AlgEquiv.symm_apply_eq, map_add, complexSplitting_tmul, complexSplitting_tmul]
  ext <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem complex_h₀ (t : ℂˣ × ℂˣ) :
    h₀.complex t = adGL ℂ Pm * dEl (t.2 / t.1) * (adGL ℂ Pm)⁻¹ := by
  have hρ : Units.map (complexRep ℂ).toMonoidHom
      (Units.map complexSplitting.symm.toMonoidHom (MulEquiv.prodUnits.symm t)) = Pm * Dg t *
          Pm⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    change complexRep ℂ (complexSplitting.symm ((t.1 : ℂ), (t.2 : ℂ))) * Pm.1 = (Pm.1 * (Dg t).1)
    rw [complexSplitting_symm, map_add, complexRep_tmul, complexRep_tmul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pm, Dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  change adGL ℂ (Units.map (complexRep ℂ).toMonoidHom
      (Units.map complexSplitting.symm.toMonoidHom (MulEquiv.prodUnits.symm t))) = _
  rw [hρ, map_mul, map_mul, map_inv]
  congr 2
  apply soq_ext
  rw [mat_adGL]
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, Dg, dEl, Dm, detInv] <;> field_simp

/-- `ℂ[ε] → ℂ[ε]`, `ε ↦ cε`. -/
abbrev mapχ (c : ℂ) : DualNumber ℂ →+* DualNumber ℂ :=
  ((TrivSqZeroExt.map ((c • LinearMap.id : ℂ →ₗ[ℂ] ℂ))).restrictScalars ℚ).toRingHom

/-- `ℂ → ℂ[ε]`. -/
abbrev inlR : ℂ →+* DualNumber ℂ := (TrivSqZeroExt.inlAlgHom ℚ ℂ ℂ).toRingHom

/-- `ℂ[ε] → ℂ`. -/
abbrev fstR : DualNumber ℂ →+* ℂ := (TrivSqZeroExt.fstHom ℚ ℂ ℂ).toRingHom

theorem mapχ_inl (c z : ℂ) : mapχ c (inlR z) = inlR z := by ext <;> simp [mapχ]

theorem inl_mul_of_fst (r : ℂ) (α : DualNumber ℂ) (h : α.fst = 0) : inlR r * α = mapχ r α := by
  ext <;> simp [h, mapχ]

theorem soqMap_mapχ_one (k : soq (DualNumber ℂ)) : soqMap (mapχ 1) k = k :=
  soq_ext (Matrix.ext fun i j => TrivSqZeroExt.ext (by simp [mapχ]) (by simp [mapχ]))

theorem sv1_Xplus : ∀ h ∈ Xplus, h.SV1 := by
  rintro h ⟨g, -, hg⟩ ⟨(x : soq (DualNumber ℂ)), hx⟩
  change soqMap fstR x = 1 at hx
  let Gc : soq ℂ := ((restrictScalarsReal ⋙ PGL2).map
    (CommAlgCat.ofHom (Algebra.ofId ℝ (CommAlgCat.of ℝ ℂ)))).hom g
  set P : soq ℂ := Gc * adGL ℂ Pm
  have hcx : ∀ t, h.complex t = (P * dEl (t.2 / t.1) * P⁻¹ : soq ℂ) := by
    intro t
    change (h.hom.app (CommAlgCat.of ℝ ℂ)).hom _ = _
    rw [hg (CommAlgCat.of ℝ ℂ)]
    change Gc * (show soq ℂ from h₀.complex t) * Gc⁻¹ = _
    rw [complex_h₀]; simp only [P]; group
  set Pε := soqMap inlR P
  have hPχ : ∀ c, soqMap (mapχ c) Pε = Pε := fun c =>
    soq_ext (Matrix.ext fun i j => mapχ_inl c _)
  have hPf : soqMap fstR Pε = P := soq_ext (by ext i j; simp [Pε])
  set y := Pε⁻¹ * x * Pε
  have hyf : soqMap fstR y = 1 := by
    simp only [y, map_mul, map_inv, hPf, hx, mul_one, inv_mul_cancel]
  have hfst : ∀ i j, (mat y i j).fst = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i j => by
    have := congrArg (fun k : soq ℂ => mat k i j) hyf
    simpa using this
  have hu : IsUnit (mat y 0 0) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst]; simp
  have hdec := corner_decomp y hu.unit hu.unit_spec.symm
  set τ := hu.unit with hτdef
  set α := -(mat y 1 0) * ((τ⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) with hαdef
  set β := -(mat y 0 1) * ((τ⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) *
    (algebraMap ℚ (DualNumber ℂ) 2⁻¹) with hβdef
  have hα : α.fst = 0 := by simp [α, hfst]
  have hβ : β.fst = 0 := by simp [β, hfst]
  have hτ1 : Units.map (fstR : DualNumber ℂ →* ℂ) τ = 1 :=
    Units.ext (by simp [τ, hfst])
  have hD : ∀ t : ℂˣ × ℂˣ, soqMap inlR (h.complex t) =
      Pε * dEl (Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1)) * Pε⁻¹ := fun t => by
    rw [hcx, map_mul, map_mul, map_inv, dEl_map]
  have hinv : ∀ t : ℂˣ × ℂˣ, (((Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1))⁻¹ :
      (DualNumber ℂ)ˣ) : DualNumber ℂ) = inlR ((t.1 / t.2 : ℂˣ) : ℂ) := fun t => by
    rw [← map_inv, inv_div]; rfl
  refine ⟨⟨Pε * lEl α * Pε⁻¹, ?_⟩, ⟨Pε * dEl τ * Pε⁻¹, ?_⟩, ⟨Pε * uEl β * Pε⁻¹, ?_⟩,
    fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · change soqMap fstR (Pε * lEl α * Pε⁻¹) = 1
    rw [map_mul, map_mul, map_inv, lEl_map, hPf, show fstR α = 0 from hα, lEl_zero]; group
  · change soqMap fstR (Pε * dEl τ * Pε⁻¹) = 1
    rw [map_mul, map_mul, map_inv, dEl_map, hPf, hτ1, dEl_one]; group
  · change soqMap fstR (Pε * uEl β * Pε⁻¹) = 1
    rw [map_mul, map_mul, map_inv, uEl_map, hPf, show fstR β = 0 from hβ, uEl_zero]; group
  · change soqMap inlR (h.complex t) * (Pε * lEl α * Pε⁻¹) * (soqMap inlR (h.complex t))⁻¹ =
      soqMap (mapχ ((((MonoidHom.fst ℂˣ ℂˣ / MonoidHom.snd ℂˣ ℂˣ) t : ℂˣ) : ℂ)))
        (Pε * lEl α * Pε⁻¹)
    rw [hD, map_mul, map_mul, map_inv, hPχ, lEl_map]
    have e := dEl_conj_lEl (Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1)) α
    rw [hinv, inl_mul_of_fst _ _ hα] at e
    simp only [MonoidHom.div_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]
    rw [← e]; group
  · change soqMap inlR (h.complex t) * (Pε * dEl τ * Pε⁻¹) * (soqMap inlR (h.complex t))⁻¹ =
      soqMap (mapχ ((((1 : ℂˣ × ℂˣ →* ℂˣ) t : ℂˣ) : ℂ))) (Pε * dEl τ * Pε⁻¹)
    rw [hD, MonoidHom.one_apply, Units.val_one, soqMap_mapχ_one]
    have e := dEl_comm (Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1)) τ
    calc _ = Pε * (dEl (Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1)) * dEl τ) *
          (dEl (Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1)))⁻¹ * Pε⁻¹ := by group
      _ = _ := by rw [e]; group
  · change soqMap inlR (h.complex t) * (Pε * uEl β * Pε⁻¹) * (soqMap inlR (h.complex t))⁻¹ =
      soqMap (mapχ ((((MonoidHom.snd ℂˣ ℂˣ / MonoidHom.fst ℂˣ ℂˣ) t : ℂˣ) : ℂ)))
        (Pε * uEl β * Pε⁻¹)
    rw [hD, map_mul, map_mul, map_inv, hPχ, uEl_map]
    have e := dEl_conj_uEl (Units.map (inlR : ℂ →* DualNumber ℂ) (t.2 / t.1)) β
    rw [Units.coe_map, MonoidHom.coe_coe, inl_mul_of_fst _ _ hβ] at e
    simp only [MonoidHom.div_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]
    rw [← e]; group
  · apply Subtype.ext
    show x = (Pε * lEl α * Pε⁻¹) * (Pε * dEl τ * Pε⁻¹) * (Pε * uEl β * Pε⁻¹)
    calc x = Pε * y * Pε⁻¹ := by simp only [y]; group
      _ = _ := by rw [hdec]; group

section GL2Diagram

open Polynomial ShimuraDatum.ConnectedDatumSanity

/-- `[[1, x], [0, 1]]`. -/
def uG {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `[[1, 0], [x, 1]]`. -/
def lG {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨!![1, 0; x, 1], !![1, 0; -x, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `diag (t, 1)`. -/
def dG {R : Type*} [CommRing R] (t : Rˣ) : GL (Fin 2) R :=
  ⟨!![(t : R), 0; 0, 1], !![((t⁻¹ : Rˣ) : R), 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `diag (t, t⁻¹)`. -/
def sG {R : Type*} [CommRing R] (t : Rˣ) : GL (Fin 2) R :=
  ⟨!![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)], !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `[[0, 1], [1, 0]]`. -/
def wG {R : Type*} [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem adGL_uG {R : Type*} [CommRing R] (x : R) : adGL R (uG x) = uEl x :=
  soq_ext (by
    rw [mat_adGL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uG, adMat, uEl, Um, detInv, Matrix.det_fin_two_of] <;> ring)

theorem adGL_lG {R : Type*} [CommRing R] (x : R) : adGL R (lG x) = lEl x :=
  soq_ext (by
    rw [mat_adGL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lG, adMat, lEl, Lm, detInv, Matrix.det_fin_two_of] <;> ring)

theorem adGL_dG {R : Type*} [CommRing R] (t : Rˣ) : adGL R (dG t) = dEl t := by
  have h : ((t⁻¹ : Rˣ) : R) * t = 1 := Units.inv_mul t
  refine soq_ext ?_
  rw [mat_adGL]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dG, adMat, dEl, Dm, detInv, Matrix.det_fin_two_of] <;>
    first | rfl | linear_combination (t : R) * h | linear_combination h

/-- Every `y ∈ SO(q)(S)` with unit corner is `Ad` of an element of `GL₂(S)`. -/
theorem mem_range_adGL_of_corner {S : Type*} [CommRing S] [Algebra ℚ S] (y : soq S) (τ : Sˣ)
    (hy : mat y 0 0 = τ) : y ∈ (adGL S).range := by
  rw [corner_decomp y τ hy]
  exact ⟨lG _ * dG τ * uG _, by rw [map_mul, map_mul, adGL_lG, adGL_dG, adGL_uG]⟩

theorem mem_of_two_mul_mem {R : Type*} [CommRing R] [Algebra ℚ R] (P : Ideal R) {m : R}
    (h : 2 * m ∈ P) : m ∈ P := by
  have e : m = algebraMap ℚ R (1 / 2) * (2 * m) := by
    rw [← mul_assoc, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [e]; exact P.mul_mem_left _ h

theorem cornerPoly_notMem {R : Type} [CommRing R] [Algebra ℚ R] (x : soq R) (P : Ideal R)
    [hP : P.IsPrime] : cornerPoly x ∉ Ideal.map C P := by
  intro h
  rw [Ideal.mem_map_C_iff] at h
  have c : ∀ k, (cornerPoly x).coeff k = (if k = 0 then mat x 0 0 else 0) +
      (if k = 1 then -2 * mat x 1 0 else 0) + (if k = 2 then -mat x 2 0 else 0) +
      (if k = 3 then -mat x 0 1 else 0) + (if k = 4 then 2 * mat x 1 1 else 0) +
      (if k = 5 then mat x 2 1 else 0) + (if k = 6 then -mat x 0 2 else 0) +
      (if k = 7 then 2 * mat x 1 2 else 0) + (if k = 8 then mat x 2 2 else 0) := fun k => by
    simp only [cornerPoly, coeff_add, coeff_C_mul_X_pow, coeff_C]
  have g : ∀ k, _ ∈ P := fun k => (c k) ▸ h k
  have e00 : mat x 0 0 ∈ P := by simpa using g 0
  have e10 : mat x 1 0 ∈ P := mem_of_two_mul_mem P (by simpa using g 1)
  have e20 : mat x 2 0 ∈ P := by simpa using g 2
  have e01 : mat x 0 1 ∈ P := by simpa using g 3
  have e11 : mat x 1 1 ∈ P := mem_of_two_mul_mem P (by simpa using g 4)
  have e21 : mat x 2 1 ∈ P := by simpa using g 5
  have e02 : mat x 0 2 ∈ P := by simpa using g 6
  have e12 : mat x 1 2 ∈ P := mem_of_two_mul_mem P (by simpa using g 7)
  have e22 : mat x 2 2 ∈ P := by simpa using g 8
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (mat x * mat x⁻¹) 0 0 = 1 := by rw [mat_mul_inv]; rfl
  rw [← h1, Matrix.mul_apply, Fin.sum_univ_three]
  exact P.add_mem (P.add_mem (P.mul_mem_right _ e00) (P.mul_mem_right _ e01))
    (P.mul_mem_right _ e02)

theorem faithfullyFlat_loc {R : Type} [CommRing R] [Algebra ℚ R] (y : soq R) :
    ((algebraMap R[X] (Localization.Away (cornerPoly y))).comp C).FaithfullyFlat := by
  set S := Localization.Away (cornerPoly y)
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨?_, fun P => ?_⟩
  · refine RingHom.Flat.comp ?_ ?_
    · rw [← Polynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]; infer_instance
    · rw [RingHom.flat_algebraMap_iff]; infer_instance
  · have hPX : (Ideal.map C P.asIdeal : Ideal R[X]).IsPrime := by
      haveI := P.2; exact Ideal.isPrime_map_C_of_isPrime
    have hdisj : Disjoint (Submonoid.powers (cornerPoly y) : Set R[X])
        (Ideal.map C P.asIdeal : Set R[X]) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact cornerPoly_notMem y P.asIdeal (hPX.mem_of_pow_mem n hn)
    refine ⟨⟨Ideal.map (algebraMap R[X] S) (Ideal.map C P.asIdeal),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (cornerPoly y)) S _ hPX
        hdisj⟩, ?_⟩
    ext1
    have key : Ideal.comap (algebraMap R[X] S) (Ideal.map (algebraMap R[X] S)
        (Ideal.map C P.asIdeal)) = Ideal.map C P.asIdeal :=
      IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers (cornerPoly y)) S hPX hdisj
    change Ideal.comap C (Ideal.comap (algebraMap R[X] S) (Ideal.map (algebraMap R[X] S)
      (Ideal.map C P.asIdeal))) = P.asIdeal
    rw [key]
    ext r
    rw [Ideal.mem_comap, Ideal.mem_map_C_iff]
    refine ⟨fun h => by simpa using h 0, fun h n => ?_⟩
    rw [coeff_C]
    split_ifs
    · exact h
    · exact P.asIdeal.zero_mem

theorem finitePresentation_loc {R : Type} [CommRing R] [Algebra ℚ R] (y : soq R) :
    ((algebraMap R[X] (Localization.Away (cornerPoly y))).comp C).FinitePresentation :=
  RingHom.finitePresentation_stableUnderComposition _ _
    (by rw [← Polynomial.algebraMap_eq, RingHom.finitePresentation_algebraMap]; infer_instance)
    (by
      rw [RingHom.finitePresentation_algebraMap]
      exact IsLocalization.Away.finitePresentation (cornerPoly y))

/-- `Ad : GL₂ → PGL₂` is fppf-locally surjective: over `R[X][1/p]`, `p` the corner polynomial. -/
theorem adNat_locally_surjective (R : CommAlgCat.{0} ℚ) (y : PGL2.obj R) :
    ∃ (S : CommAlgCat.{0} ℚ) (f : R ⟶ S), f.hom.toRingHom.FaithfullyFlat ∧
      f.hom.toRingHom.FinitePresentation ∧
        ∃ g : GL2.obj S, (adNat.app S).hom g = (PGL2.map f).hom y := by
  let y' : soq R := y
  let e := algebraMap R[X] (Localization.Away (cornerPoly y'))
  let S := CommAlgCat.of ℚ (Localization.Away (cornerPoly y'))
  let f : R ⟶ S := CommAlgCat.ofHom (e.comp C).toRatAlgHom
  refine ⟨S, f, faithfullyFlat_loc y', finitePresentation_loc y', ?_⟩
  have hu : IsUnit (e (cornerPoly y')) := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨g, hg⟩ := mem_range_adGL_of_corner
    (uEl (e X) * soqMap (e.comp C) y' * lEl (e X ^ 3)) hu.unit (by rw [corner_eq]; rfl)
  refine ⟨uG (-(e X)) * g * lG (-(e X ^ 3)), ?_⟩
  change adGL _ (uG (-(e X)) * g * lG (-(e X ^ 3))) = soqMap (e.comp C) y'
  rw [map_mul, map_mul, hg, adGL_uG, adGL_lG, ← uEl_inv, ← lEl_inv]
  group

/-- `g ∈ GL₂(R)` is scalar. -/
def IsScalarG {R : Type*} [CommRing R] (g : GL (Fin 2) R) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) R) 0 0 = (g : Matrix (Fin 2) (Fin 2) R) 1 1

theorem scalar_aux {R : Type*} [CommRing R] [Algebra ℚ R] {a b c d δ : R}
    (hδ : δ * (a * d - b * c) = 1) (e00 : δ * a ^ 2 = 1) (e01 : δ * (-2 * a * b) = 0)
    (e10 : δ * (-a * c) = 0) (e11 : δ * (a * d + b * c) = 1) : b = 0 ∧ c = 0 ∧ a = d := by
  have hab : a * b = 0 := eq_zero_of_two_mul (by
    linear_combination (-(a * d - b * c)) * e01 - 2 * a * b * hδ)
  have hac : a * c = 0 := by linear_combination (-(a * d - b * c)) * e10 - a * c * hδ
  have hb : b = 0 := by linear_combination (-b) * e00 + δ * a * hab
  have hc : c = 0 := by linear_combination (-c) * e00 + δ * a * hac
  refine ⟨hb, hc, ?_⟩
  rw [hb, hc] at e11
  linear_combination d * e00 - a * e11

theorem isScalarG_of_adGL {R : Type*} [CommRing R] [Algebra ℚ R] (g : GL (Fin 2) R)
    (h : adGL R g = 1) : IsScalarG g := by
  have E : ∀ i j, mat (adGL R g) i j = (1 : Matrix (Fin 3) (Fin 3) R) i j := fun i j => by
    rw [h]; rfl
  simp only [mat_adGL] at E
  exact scalar_aux (detInv_mul_det g) (by simpa [adMat] using E 0 0)
    (by simpa [adMat] using E 0 1) (by simpa [adMat] using E 1 0) (by simpa [adMat] using E 1 1)

theorem adGL_of_isScalarG {R : Type*} [CommRing R] (g : GL (Fin 2) R) (hg : IsScalarG g) :
    adGL R g = 1 := by
  have hδ := detInv_mul_det g
  obtain ⟨hb, hc, hd⟩ := hg
  rw [hb, hc, ← hd] at hδ
  refine soq_ext ?_
  rw [mat_adGL, hb, hc, ← hd]
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat] <;> linear_combination hδ

theorem mem_center_GL2_iff (R : CommAlgCat.{0} ℚ) (g : GL (Fin 2) R) :
    (show GL2.obj R from g) ∈ AlgebraicGroup.center GL2 R ↔ IsScalarG g := by
  constructor
  · intro hg
    have hc : ∀ h : GL (Fin 2) R, g * h = h * g := fun h => by
      have h' := hg.2 R (𝟙 R) h trivial
      rw [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] at h'
      exact h'.eq
    have eU := congrArg (fun k : GL (Fin 2) R => (k : Matrix (Fin 2) (Fin 2) R)) (hc (uG 1))
    have eL := congrArg (fun k : GL (Fin 2) R => (k : Matrix (Fin 2) (Fin 2) R)) (hc (lG 1))
    have u00 := congrFun (congrFun eU 0) 0
    have u01 := congrFun (congrFun eU 0) 1
    have l00 := congrFun (congrFun eL 0) 0
    simp [uG, lG, Matrix.mul_apply, Fin.sum_univ_two] at u00 u01 l00
    exact ⟨l00, u00, by linear_combination u01⟩
  · rintro ⟨hb, hc, hd⟩
    refine ⟨trivial, fun S f h _ => ?_⟩
    apply Units.ext
    change ((g : Matrix (Fin 2) (Fin 2) R).map f.hom) *
        (Units.val (α := Matrix (Fin 2) (Fin 2) S) h) =
      (Units.val (α := Matrix (Fin 2) (Fin 2) S) h) * (g : Matrix (Fin 2) (Fin 2) R).map f.hom
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hc, hd] <;> ring

/-- `Ad : GL₂ → PGL₂` is the adjoint quotient: its kernel is the centre (the scalars). -/
theorem isAdjointQuotient_adNat : AlgebraicGroup.IsAdjointQuotient adNat where
  corepresentable := isCorepresentable_PGL2
  ker_eq_center R := by
    ext g
    rw [MonoidHom.mem_ker]
    exact ⟨fun h => (mem_center_GL2_iff R g).2 (isScalarG_of_adGL (R := R) g h),
      fun h => adGL_of_isScalarG (R := R) g ((mem_center_GL2_iff R g).1 h)⟩
  locally_surjective := adNat_locally_surjective

/-- `det : GL₂ → 𝔾_m`, natural. -/
def detNat : GL2 ⟶ gmQ ⋙ forget₂ CommGrpCat GrpCat where
  app A := GrpCat.ofHom (Matrix.GeneralLinearGroup.det : GL (Fin 2) A →* Aˣ)
  naturality A B f := by
    ext g
    apply Units.ext
    exact (RingHom.map_det f.hom.toRingHom (Units.val (α := Matrix (Fin 2) (Fin 2) A) g)).symm

/-- `t ↦ diag (t, 1)`. -/
def dGHom (R : Type*) [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun := dG
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [dG])
  map_mul' s t := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dG, Matrix.mul_apply, Fin.sum_univ_two])

theorem map_conj_comm {G A : Type*} [Group G] [CommGroup A] (φ : G →* A) (a b : G) :
    φ (a * b * a⁻¹) = φ b := by
  rw [map_mul, map_mul, map_inv, mul_comm (φ a), mul_inv_cancel_right]

theorem eq_one_of_mul_self {A : Type*} [CommGroup A] {a : A} (h : a * a = a) : a = 1 := by
  simpa using h

theorem kill_uG {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} [CommGroup A]
    (φ : GL (Fin 2) R →* A) (x : R) : φ (uG x) = 1 := by
  have h1 : uG (2 * x) = uG x * uG x := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [uG, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have h2 : dG two * uG x * (dG two)⁻¹ = uG (2 * x) := Units.ext (by
    have e : ((two : Rˣ) : R) = 2 := by simp [two, map_ofNat]
    have e' : ((two : Rˣ) : R) * ((two⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    change !![((two : Rˣ) : R), 0; 0, 1] * !![1, x; 0, 1] * !![((two⁻¹ : Rˣ) : R), 0; 0, 1] =
      !![1, 2 * x; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination x * e | linear_combination e')
  apply eq_one_of_mul_self
  rw [← map_mul, ← h1, ← h2, map_conj_comm]

theorem kill_lG {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} [CommGroup A]
    (φ : GL (Fin 2) R →* A) (x : R) : φ (lG x) = 1 := by
  have h1 : lG (2 * x) = lG x * lG x := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lG, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have h2 : (dG two)⁻¹ * lG x * dG two = lG (2 * x) := Units.ext (by
    have e : ((two : Rˣ) : R) = 2 := by simp [two, map_ofNat]
    have e' : ((two : Rˣ) : R) * ((two⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    change !![((two⁻¹ : Rˣ) : R), 0; 0, 1] * !![1, 0; x, 1] * !![((two : Rˣ) : R), 0; 0, 1] =
      !![1, 0; 2 * x, 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination x * e | linear_combination e')
  have h3 := map_conj_comm φ (dG two)⁻¹ (lG x)
  rw [inv_inv, h2] at h3
  apply eq_one_of_mul_self
  rw [← map_mul, ← h1, h3]

theorem kill_sG {R : Type*} [CommRing R] {A : Type*} [CommGroup A]
    (φ : GL (Fin 2) R →* A) (t : Rˣ) : φ (sG t) = 1 := by
  have h : sG t * (wG * dG t * wG⁻¹) = dG t := Units.ext (by
    have e' : ((t : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    change !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] * (!![0, 1; 1, 0] * !![(t : R), 0; 0, 1] *
      !![0, 1; 1, 0]) = !![(t : R), 0; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e'])
  have h' := congrArg φ h
  rw [map_mul, map_conj_comm] at h'
  simpa using h'

/-- A homomorphism from `GL₂(R)` to a commutative group kills `h ∈ SL₂(R)` with unit corner. -/
theorem kill_sl {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} [CommGroup A]
    (φ : GL (Fin 2) R →* A) (h : GL (Fin 2) R) (hdet : (h : Matrix (Fin 2) (Fin 2) R).det = 1)
    (τ : Rˣ) (h00 : (h : Matrix (Fin 2) (Fin 2) R) 0 0 = τ) : φ h = 1 := by
  set u : R := ((τ⁻¹ : Rˣ) : R)
  have hu : (τ : R) * u = 1 := Units.mul_inv τ
  have e : h = lG ((h : Matrix (Fin 2) (Fin 2) R) 1 0 * u) * sG τ *
      uG ((h : Matrix (Fin 2) (Fin 2) R) 0 1 * u) := by
    rw [Matrix.det_fin_two, h00] at hdet
    apply Units.ext
    change (h : Matrix (Fin 2) (Fin 2) R) = !![1, 0; (h : Matrix (Fin 2) (Fin 2) R) 1 0 * u, 1] *
      !![(τ : R), 0; 0, u] * !![1, (h : Matrix (Fin 2) (Fin 2) R) 0 1 * u; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00]
    · linear_combination (-(h : Matrix (Fin 2) (Fin 2) R) 0 1) * hu
    · linear_combination (-(h : Matrix (Fin 2) (Fin 2) R) 1 0) * hu
    · linear_combination (-((h : Matrix (Fin 2) (Fin 2) R) 1 0 *
        (h : Matrix (Fin 2) (Fin 2) R) 0 1 * u) - (h : Matrix (Fin 2) (Fin 2) R) 1 1) * hu +
          u * hdet
  rw [e, map_mul, map_mul, kill_uG, kill_lG, kill_sG, mul_one, mul_one]

theorem tmap_injective {T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}}
    (hT : (T ⋙ forget CommGrpCat).IsCorepresentable) {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B)
    (hf : Function.Injective f.hom) : Function.Injective (T.map f).hom := by
  obtain ⟨C, ⟨e⟩⟩ := hT.has_corepresentation
  intro a b hab
  apply e.homEquiv.symm.injective
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply hf
  have ha := e.homEquiv_symm_comp a f
  have hb := e.homEquiv_symm_comp b f
  have : e.homEquiv.symm ((T ⋙ forget CommGrpCat).map f a) =
      e.homEquiv.symm ((T ⋙ forget CommGrpCat).map f b) := by
    simp only [Functor.comp_map]
    exact congrArg _ hab
  rw [← ha, ← hb] at this
  exact congrArg (fun k : C ⟶ B => k.hom x) this

/-- The corner `(U(X) g)₀₀ = g₀₀ + g₁₀ X`. -/
def cornerGL {R : Type*} [CommRing R] (g : GL (Fin 2) R) : R[X] :=
  C ((g : Matrix (Fin 2) (Fin 2) R) 0 0) + C ((g : Matrix (Fin 2) (Fin 2) R) 1 0) * X

theorem cornerGL_mem {R : Type*} [CommRing R] (g : GL (Fin 2) R) :
    cornerGL g ∈ nonZeroDivisors R[X] := by
  by_contra h
  obtain ⟨a, ha, hp⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp h
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hp
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hp
  simp [cornerGL, coeff_X] at c0 c1
  apply ha
  have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => a * M 0 0)
    (congrArg Units.val (inv_mul_cancel g))
  simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, mul_one] at hd
  linear_combination -hd + (((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0) * c0 +
    (((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) * c1

/-- Every homomorphism `φ : GL₂ → T` to a commutative affine group factors through `det`:
`φ(g) = φ(diag(det g, 1))`, read after the injective extension `R → R[X][1/(g₀₀ + g₁₀X)]`. -/
theorem factor_det {T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}}
    (hT : (T ⋙ forget CommGrpCat).IsCorepresentable) (φ : GL2 ⟶ T ⋙ forget₂ CommGrpCat GrpCat)
    (R : CommAlgCat.{0} ℚ) (g : GL (Fin 2) R) :
    (φ.app R).hom g = (φ.app R).hom (dG (Matrix.GeneralLinearGroup.det g)) := by
  let g' : GL (Fin 2) R := g
  let e := algebraMap R[X] (Localization.Away (cornerGL g'))
  let S := CommAlgCat.of ℚ (Localization.Away (cornerGL g'))
  let f : R ⟶ S := CommAlgCat.ofHom (e.comp C).toRatAlgHom
  have hinj : Function.Injective f.hom := by
    change Function.Injective (e.comp C)
    rw [RingHom.coe_comp]
    exact (IsLocalization.injective _ (Submonoid.powers_le.mpr (cornerGL_mem g'))).comp
      C_injective
  apply tmap_injective hT f hinj
  have nat : ∀ z : GL2.obj R, (T.map f).hom ((φ.app R).hom z) = (φ.app S).hom ((GL2.map f).hom z) :=
    fun z => (congrArg (fun m => m.hom z) (φ.naturality f)).symm
  refine (nat g).trans (Eq.trans ?_ (nat _).symm)
  set gS : GL (Fin 2) (Localization.Away (cornerGL g')) := (GL2.map f).hom g
  set ψ : GL (Fin 2) (Localization.Away (cornerGL g')) →* T.obj S := (φ.app S).hom
  set d := Matrix.GeneralLinearGroup.det gS
  have hd : (GL2.map f).hom (dG (Matrix.GeneralLinearGroup.det g')) = dG d := Units.ext (by
    change (Units.val (α := Matrix (Fin 2) (Fin 2) R) (dG (Matrix.GeneralLinearGroup.det g'))).map
      f.hom = Units.val (α := Matrix (Fin 2) (Fin 2) (Localization.Away (cornerGL g'))) (dG d)
    have hdd : ((d : (Localization.Away (cornerGL g'))ˣ) : Localization.Away (cornerGL g')) =
        f.hom ((Matrix.GeneralLinearGroup.det g' : Rˣ) : R) :=
      (RingHom.map_det f.hom.toRingHom (Units.val (α := Matrix (Fin 2) (Fin 2) R) g')).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [dG, hdd])
  change ψ gS = ψ ((GL2.map f).hom (dG (Matrix.GeneralLinearGroup.det g')))
  rw [hd]
  have hu : IsUnit (e (cornerGL g')) := IsLocalization.Away.algebraMap_isUnit _
  set h := (dG d)⁻¹ * (uG (e X) * gS)
  have hdet : (Units.val (α := Matrix (Fin 2) (Fin 2) (Localization.Away (cornerGL g'))) h).det =
      1 := by
    have e1 : Matrix.GeneralLinearGroup.det (dG d) = d := Units.ext (by simp [dG])
    have e2 : Matrix.GeneralLinearGroup.det (uG (e X)) = 1 := Units.ext (by simp [uG])
    have := congrArg Units.val (show Matrix.GeneralLinearGroup.det h = 1 by
      simp only [h, map_mul, map_inv]
      rw [e1, e2, one_mul, inv_mul_cancel])
    simpa using this
  have hU : (Units.val (α := Matrix (Fin 2) (Fin 2) (Localization.Away (cornerGL g')))
      (uG (e X) * gS)) 0 0 = e (cornerGL g') := by
    change (!![1, e X; 0, 1] * (Units.val (α := Matrix (Fin 2) (Fin 2) R) g').map (e.comp C)) 0 0 =
      e (cornerGL g')
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    show 1 * e (C ((g' : Matrix (Fin 2) (Fin 2) R) 0 0)) +
      e X * e (C ((g' : Matrix (Fin 2) (Fin 2) R) 1 0)) =
        e (C ((g' : Matrix (Fin 2) (Fin 2) R) 0 0) + C ((g' : Matrix (Fin 2) (Fin 2) R) 1 0) * X)
    rw [map_add, map_mul]
    ring
  have h00 : (Units.val (α := Matrix (Fin 2) (Fin 2) (Localization.Away (cornerGL g'))) h) 0 0 =
      ((d⁻¹ * hu.unit : (Localization.Away (cornerGL g'))ˣ) : Localization.Away (cornerGL g')) := by
    rw [Units.val_mul d⁻¹ hu.unit, IsUnit.unit_spec, ← hU]
    change (!![((d⁻¹ : (Localization.Away (cornerGL g'))ˣ) : Localization.Away (cornerGL g')), 0;
      0, 1] * Units.val (α := Matrix (Fin 2) (Fin 2) (Localization.Away (cornerGL g')))
        (uG (e X) * gS)) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hk := kill_sl ψ h hdet _ h00
  have eq : gS = (uG (e X))⁻¹ * dG d * h := by simp only [h]; group
  rw [eq, map_mul, map_mul, hk, map_inv, kill_uG, inv_one, one_mul, mul_one]

/-- `det : GL₂ → 𝔾_m` is the quotient by the derived group `SL₂`. -/
theorem isQuotientByDerivedGroup_detNat : AlgebraicGroup.IsQuotientByDerivedGroup detNat := by
  refine ⟨isTorus_gmQ.1, fun T hcor φ => ?_⟩
  let ψ : gmQ ⟶ T :=
    { app := fun R => CommGrpCat.ofHom ((φ.app R).hom.comp (dGHom R))
      naturality := fun R S f => by
        ext t
        have h1 := congrArg (fun m => m.hom (dG t)) (φ.naturality f)
        have hdG : dGHom S ((gmQ.map f).hom t) = (GL2.map f).hom (dG t) := Units.ext (by
          change Units.val (α := Matrix (Fin 2) (Fin 2) S) (dG (Units.map (f.hom : R →* S) t)) =
            (Units.val (α := Matrix (Fin 2) (Fin 2) R) (dG t)).map f.hom
          ext i j; fin_cases i <;> fin_cases j <;> simp [dG] <;> rfl)
        exact (congrArg (φ.app S).hom hdG).trans h1 }
  refine ⟨ψ, ?_, fun ψ' hψ' => ?_⟩
  · ext R g
    exact (factor_det hcor φ R g).symm
  · ext R t
    have h := congrArg (fun α => (α.app R).hom (dG t)) hψ'
    have hdet : Matrix.GeneralLinearGroup.det (dG t) = t := Units.ext (by simp [dG])
    change (ψ'.app R).hom t = (φ.app R).hom (dG t)
    refine Eq.trans ?_ h
    change _ = (ψ'.app R).hom (Matrix.GeneralLinearGroup.det (dG t))
    rw [hdet]

/-- `Z₀` of `GL₂` over `ℚ` with `π = det`: `g ∈ derivedCenter detNat` iff `g` is a
scalar `a` with `det g = a² = 1`, i.e. `Z₀ = μ₂`, the centre of `SL₂`. -/
theorem mem_derivedCenter_detNat_iff (R : CommAlgCat.{0} ℚ) (g : GL (Fin 2) R) :
    (show GL2.obj R from g) ∈ AlgebraicGroup.derivedCenter detNat R ↔
      IsScalarG g ∧ Matrix.GeneralLinearGroup.det g = 1 := by
  constructor
  · intro hg
    have hc : ∀ h : GL (Fin 2) R, Matrix.GeneralLinearGroup.det h = 1 → g * h = h * g :=
      fun h hh => by
        have h' := hg.2 R (𝟙 R) h (MonoidHom.mem_ker.mpr hh)
        rw [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] at h'
        exact h'.eq
    have dU : Matrix.GeneralLinearGroup.det (uG (1 : R)) = 1 :=
      Units.ext (by simp only [Matrix.GeneralLinearGroup.val_det_apply, uG,
        Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, Units.val_one])
    have dL : Matrix.GeneralLinearGroup.det (lG (1 : R)) = 1 :=
      Units.ext (by simp only [Matrix.GeneralLinearGroup.val_det_apply, lG,
        Matrix.det_fin_two_of, mul_one, sub_zero, Units.val_one])
    have eU := congrArg (fun k : GL (Fin 2) R => (k : Matrix (Fin 2) (Fin 2) R)) (hc (uG 1) dU)
    have eL := congrArg (fun k : GL (Fin 2) R => (k : Matrix (Fin 2) (Fin 2) R)) (hc (lG 1) dL)
    have u00 := congrFun (congrFun eU 0) 0
    have u01 := congrFun (congrFun eU 0) 1
    have l00 := congrFun (congrFun eL 0) 0
    simp only [uG, Fin.isValue, Units.val_mul, Matrix.mul_apply, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero,
      add_zero, one_mul, left_eq_add, lG, zero_mul, add_eq_left] at u00 u01 l00
    exact ⟨⟨l00, u00, by linear_combination u01⟩, MonoidHom.mem_ker.mp hg.1⟩
  · rintro ⟨hs, hdet⟩
    exact ⟨MonoidHom.mem_ker.mpr hdet,
      fun S f h _ => ((mem_center_GL2_iff R g).2 hs).2 S f h trivial⟩

/-- Near miss: the trivial map `GL₂ → 1` over `ℚ` does not exhibit `GL₂/SL₂` (`det` would
factor through `1`, but `det (diag (2, 1)) = 2 ≠ 1`). -/
theorem not_isQuotientByDerivedGroup_GL2_trivial :
    ¬ AlgebraicGroup.IsQuotientByDerivedGroup (D := (Functor.const (CommAlgCat.{0} ℚ)).obj
      (CommGrpCat.of PUnit.{1}))
      ({ app := fun _ => GrpCat.ofHom 1
         naturality := fun _ _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl) } :
        GL2 ⟶ (Functor.const (CommAlgCat.{0} ℚ)).obj (CommGrpCat.of PUnit.{1}) ⋙
          forget₂ CommGrpCat GrpCat) := by
  rintro ⟨-, h⟩
  obtain ⟨ψ, hψ, -⟩ := h gmQ isTorus_gmQ.1 detNat
  have h1 := congrArg (fun α : GL2 ⟶ gmQ ⋙ forget₂ CommGrpCat GrpCat =>
    (α.app (.of ℚ ℚ)).hom (dG (Units.mk0 (2 : ℚ) two_ne_zero))) hψ
  change (ψ.app (.of ℚ ℚ)).hom 1 =
    Matrix.GeneralLinearGroup.det (dG (Units.mk0 (2 : ℚ) two_ne_zero)) at h1
  rw [map_one] at h1
  have h3 : ((1 : ℚˣ) : ℚ) =
      ((Matrix.GeneralLinearGroup.det (dG (Units.mk0 (2 : ℚ) two_ne_zero)) : ℚˣ) : ℚ) :=
    congrArg Units.val h1
  simp only [Units.val_one, dG, Units.val_mk0, Units.val_inv_eq_inv_val,
    GeneralLinearGroup.val_det_apply, det_fin_two_of, mul_one, mul_zero, sub_zero,
    OfNat.one_ne_ofNat] at h3

/-- The structural diagram of `GL₂` over `ℚ` (Milne, *Introduction to Shimura varieties*, p. 53,
prose before (30); Deligne, *Travaux de Shimura*, 1.1): `G^ad = PGL₂ ≅ SO(q)` with
`π = Ad : GL₂ → SO(q)`, `T = 𝔾_m` with `ν = det`; so `G^der = SL₂`, `Z = 𝔾_m` (the scalars) and
`Z ∩ G^der = μ₂`. -/
def gl2Diagram : AlgebraicGroup.StructuralDiagram GL2 where
  Gad := PGL2
  ad := adNat
  isAdjointQuotient := isAdjointQuotient_adNat
  T := gmQ
  toTorus := detNat
  isQuotientByDerivedGroup := isQuotientByDerivedGroup_detNat

end GL2Diagram

end GL2Model

namespace PGL2Semisimple

open GL2Model Polynomial

open ShimuraDatum.ConnectedDatumSanity.GL2Model Polynomial

section Simple

variable {L : Type} [CommRing L]

theorem uEl_add (a b : L) : uEl a * uEl b = uEl (a + b) :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [uEl, Um, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)

theorem wEl_eq : wEl L = uEl 1 * lEl (-1) * uEl 1 :=
  soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [wEl, uEl, lEl, Um, Lm, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)

theorem lEl_eq (y : L) : lEl y = wEl L * uEl (-y) * (wEl L)⁻¹ := by
  rw [wEl_inv]
  exact soq_ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [wEl, uEl, lEl, Um, Lm, Matrix.mul_apply, Fin.sum_univ_three])

theorem soqMap_id_apply (φ : L →+* L) (hφ : ∀ a, φ a = a) (x : soq L) : soqMap φ x = x :=
  soq_ext (by ext i j; simp [hφ])

theorem wEl_ne_one : wEl L ≠ 1 ↔ Nontrivial L := by
  constructor
  · intro h; by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact h (soq_ext (Subsingleton.elim _ _))
  · intro _ h
    have := congrArg (fun g : soq L => mat g 0 0) h
    simp [wEl] at this

/-- Normal subgroups containing every `U(y)` contain `Ad w`. -/
theorem wEl_mem_of_uEl (M : Subgroup (soq L)) [M.Normal] (hU : ∀ y, uEl y ∈ M) : wEl L ∈ M := by
  have hl : ∀ y, lEl y ∈ M := fun y => by
    rw [lEl_eq]; exact ‹M.Normal›.conj_mem _ (hU _) _
  rw [wEl_eq]
  exact M.mul_mem (M.mul_mem (hU 1) (hl _)) (hU 1)

end Simple

section Field

variable {L : Type} [Field L] [IsAlgClosed L] [Algebra ℚ L]

theorem exists_good_point (x : soq L) :
    ∃ c r : L, r ≠ 0 ∧ mat (uEl c * x * lEl (c ^ 3)) 0 0 = r ^ 2 := by
  classical
  have hp : cornerPoly x ≠ 0 := nonZeroDivisors.ne_zero (cornerPoly_mem x)
  obtain ⟨c, hc⟩ : ∃ c, c ∉ (cornerPoly x).roots.toFinset := Infinite.exists_notMem_finset _
  have hc' : (cornerPoly x).eval c ≠ 0 := by
    intro h; exact hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((cornerPoly x).eval c) two_pos
  refine ⟨c, r, ?_, ?_⟩
  · rintro rfl; apply hc'; rw [← hr]; ring
  · have := corner_eq (Polynomial.evalRingHom c) x
    rw [soqMap_id_apply _ (fun a => by simp) x] at this
    simpa [hr] using this

/-- Over an algebraically closed field, a normal subgroup containing `Ad w` is everything. -/
theorem eq_top_of_wEl_mem (M : Subgroup (soq L)) [M.Normal] (hW : wEl L ∈ M) : M = ⊤ := by
  refine (Subgroup.eq_top_iff' M).mpr fun x => ?_
  obtain ⟨c, r, hr, h⟩ := exists_good_point x
  have hy := mem_of_corner M hW _ (Units.mk0 r hr) h
  have e : x = (uEl c)⁻¹ * (uEl c * x * lEl (c ^ 3)) * (lEl (c ^ 3))⁻¹ := by group
  rw [e]
  exact M.mul_mem (M.mul_mem (M.inv_mem (uEl_mem M hW _)) hy) (M.inv_mem (lEl_mem M hW _))

theorem commutator_eq_top : commutator (soq L) = ⊤ := by
  apply eq_top_of_wEl_mem
  apply wEl_mem_of_uEl
  intro y
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top (uEl (-y)))
    (Subgroup.mem_top (dEl (two (R := L))))
  rw [commutatorElement_def, uEl_comm] at h
  convert h using 2
  · rfl
  · have h2 : ((two : Lˣ) : L) = 2 := by simp [two]
    rw [h2]; ring

theorem not_isSolvable : ¬ Group.IsSolvable (soq L) := by
  intro h
  obtain ⟨n, hn⟩ := h.solvable
  have htop : ∀ m, derivedSeries (soq L) m = ⊤ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [derivedSeries_succ, ih]; exact commutator_eq_top
  rw [htop] at hn
  exact (wEl_ne_one.mpr inferInstance) ((Subgroup.eq_bot_iff_forall _).mp hn _ trivial)

omit [IsAlgClosed L] in
theorem exists_uEl_mem (M : Subgroup (soq L)) [M.Normal] (b : soq L) (hb : b ∈ M)
    (h10 : mat b 1 0 = 0) (h20 : mat b 2 0 = 0) (hne : b ≠ 1) : ∃ s : L, s ≠ 0 ∧ uEl s ∈ M := by
  have hτ : mat b 0 0 ≠ 0 := by
    intro h0
    have hd : (mat b).det = 1 := b.2.2
    rw [Matrix.det_fin_three, h10, h20, h0] at hd
    simp at hd
  set τ : Lˣ := Units.mk0 _ hτ
  have hb' := corner_decomp b τ rfl
  rw [h10, neg_zero, zero_mul, lEl_zero, one_mul] at hb'
  set β := -mat b 0 1 * ((τ⁻¹ : Lˣ) : L) * algebraMap ℚ L 2⁻¹
  have hk : b * uEl 1 * b⁻¹ * (uEl 1)⁻¹ ∈ M := by
    have := ‹M.Normal›.conj_mem _ (M.inv_mem hb) (uEl 1)
    rw [mul_assoc, mul_assoc]
    exact M.mul_mem hb (by rw [← mul_assoc]; exact this)
  have e : b * uEl 1 * b⁻¹ * (uEl 1)⁻¹ = uEl ((τ : L) - 1) := by
    rw [hb', uEl_inv, mul_inv_rev, uEl_inv]
    have : dEl τ * uEl β * uEl 1 * (uEl (-β) * (dEl τ)⁻¹) * uEl (-1) =
        (dEl τ * (uEl β * uEl 1 * uEl (-β)) * (dEl τ)⁻¹) * uEl (-1) := by group
    rw [this, uEl_add, uEl_add, show β + 1 + -β = 1 by ring, dEl_conj_uEl, uEl_add, mul_one,
      sub_eq_add_neg]
  rw [e] at hk
  by_cases h1 : (τ : L) = 1
  · have hτ1 : τ = 1 := Units.ext h1
    rw [hτ1, dEl_one, one_mul] at hb'
    refine ⟨β, fun h0 => hne ?_, hb' ▸ hb⟩
    rw [hb', h0, uEl_zero]
  · exact ⟨_, sub_ne_zero.mpr h1, hk⟩

theorem mem_range_adGL (x : soq L) : x ∈ (adGL L).range := by
  obtain ⟨c, r, hr, h⟩ := exists_good_point x
  have hy := mem_range_adGL_of_corner _ (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)) h
  have hu : ∀ a : L, uEl a ∈ (adGL L).range := fun a => ⟨uG a, adGL_uG a⟩
  have hl : ∀ a : L, lEl a ∈ (adGL L).range := fun a => ⟨lG a, adGL_lG a⟩
  have e : x = (uEl c)⁻¹ * (uEl c * x * lEl (c ^ 3)) * (lEl (c ^ 3))⁻¹ := by group
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hu _)) hy)
    (Subgroup.inv_mem _ (hl _))

theorem exists_triangular (A : GL (Fin 2) L) :
    ∃ P : GL (Fin 2) L, ((P⁻¹ * A * P : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 := by
  set a := (A : Matrix (Fin 2) (Fin 2) L) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) L) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) L) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) L) 1 1
  by_cases hc : c = 0
  · exact ⟨1, by simpa using hc⟩
  have : NeZero (2 : L) := ⟨fun h => one_ne_zero (eq_zero_of_two_mul (s := (1 : L))
    (by rw [h, zero_mul]))⟩
  obtain ⟨l, hl⟩ := exists_quadratic_eq_zero (K := L) (a := 1) (b := -(a + d))
    (c := a * d - b * c) one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  have hdet : (!![l - d, 1; c, 0] : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    simp [Matrix.det_fin_two_of, hc]
  set P := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  refine ⟨P, ?_⟩
  have hAP : (A : Matrix (Fin 2) (Fin 2) L) * (P : Matrix (Fin 2) (Fin 2) L) =
      (P : Matrix (Fin 2) (Fin 2) L) * !![l, 1; 0, a + d - l] := by
    have hP : (P : Matrix (Fin 2) (Fin 2) L) = !![l - d, 1; c, 0] := rfl
    rw [hP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, c, d]
    all_goals first | ring1 | linear_combination -hl
  have : ((P⁻¹ * A * P : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) = !![l, 1; 0, a + d - l] := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [this]; simp

theorem exists_conj_borel (n : soq L) :
    ∃ h : soq L, mat (h * n * h⁻¹) 1 0 = 0 ∧ mat (h * n * h⁻¹) 2 0 = 0 := by
  obtain ⟨A, rfl⟩ := mem_range_adGL n
  obtain ⟨P, hP⟩ := exists_triangular A
  refine ⟨adGL L P⁻¹, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, inv_inv, mat_adGL, hP]
  simp [adMat]

/-- Over an algebraically closed field of characteristic `0`, `SO(q) = PGL₂` has no nontrivial
solvable normal subgroup. -/
theorem eq_bot_of_isSolvable (M : Subgroup (soq L)) [M.Normal] (hM : Group.IsSolvable M) :
    M = ⊥ := by
  rcases M.bot_or_exists_ne_one with h | ⟨n, hn, hn1⟩
  · exact h
  exfalso
  obtain ⟨h, h10, h20⟩ := exists_conj_borel n
  have hb : h * n * h⁻¹ ∈ M := ‹M.Normal›.conj_mem _ hn _
  have hne : h * n * h⁻¹ ≠ 1 := fun e => hn1 (by
    have : n = h⁻¹ * (h * n * h⁻¹) * h := by group
    rw [this, e]; group)
  obtain ⟨s, hs, hsM⟩ := exists_uEl_mem M _ hb h10 h20 hne
  have hU : ∀ y, uEl y ∈ M := fun y => by
    by_cases hy : y = 0
    · rw [hy, uEl_zero]; exact M.one_mem
    have := ‹M.Normal›.conj_mem _ hsM (dEl (Units.mk0 (y / s) (div_ne_zero hy hs)))
    rw [dEl_conj_uEl] at this
    simpa [div_mul_cancel₀ y hs] using this
  have htop := eq_top_of_wEl_mem M (wEl_mem_of_uEl M hU)
  have : Group.IsSolvable (soq L) :=
    Group.isSolvable_of_surjective (f := M.subtype) (fun x => ⟨⟨x, htop ▸ trivial⟩, rfl⟩)
  exact not_isSolvable this

end Field

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.AffineGroupScheme

section Scheme

variable {K : Type} [Field K]

theorem isSolvable_points {N : CommAlgCat.{0} K ⥤ GrpCat.{0}}
    [(N ⋙ forget GrpCat).IsCorepresentable] (h : IsSolvable N) :
    Group.IsSolvable (N.obj (CommAlgCat.of K (AlgebraicClosure K))) :=
  h.isSolvable_points _

theorem injective_of_isClosedEmbedding {H G : CommAlgCat.{0} K ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    (ι : H ⟶ G) (hι : IsClosedEmbedding ι) (R : CommAlgCat.{0} K) :
    Function.Injective (ι.app R).hom := by
  set eH := (H ⋙ forget GrpCat).corepresentableBy
  set eG := (G ⋙ forget GrpCat).corepresentableBy
  set c := comorphism (Functor.whiskerRight ι (forget GrpCat))
  have key : ∀ φ : (H ⋙ forget GrpCat).coreprX ⟶ R,
      (ι.app R).hom (eH.homEquiv φ) = eG.homEquiv (c ≫ φ) := by
    intro φ
    rw [eG.homEquiv_comp]
    simp only [c, comorphism]
    rw [Equiv.apply_symm_apply, eH.homEquiv_eq φ]
    exact congrArg (fun m => GrpCat.Hom.hom m (eH.homEquiv (𝟙 _))) (ι.naturality φ)
  intro p p' hp
  obtain ⟨φ, rfl⟩ := eH.homEquiv.surjective p
  obtain ⟨φ', rfl⟩ := eH.homEquiv.surjective p'
  rw [key, key] at hp
  have h2 := eG.homEquiv.injective hp
  congr 1
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := hι a
  exact congrArg (fun k => k.hom b) h2

theorem surjective_of_subsingleton [IsAlgClosed K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsReduced A] [Nontrivial A] (h : Subsingleton (A →ₐ[K] K)) :
    Function.Surjective (algebraMap K A) := by
  have hpt : ∀ m : Ideal A, m.IsMaximal → ∃ φ : A →ₐ[K] K, ∀ x, φ x = 0 → x ∈ m := by
    intro m hm
    let _ := Ideal.Quotient.field m
    have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
    have : Algebra.IsIntegral K (A ⧸ m) := Algebra.IsIntegral.of_finite K _
    let e : K ≃ₐ[K] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m), fun x hx => ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : e.symm (Ideal.Quotient.mk m x) = 0 := hx
    simpa using congrArg e this
  obtain ⟨m0, hm0⟩ := Ideal.exists_maximal A
  obtain ⟨φ0, -⟩ := hpt m0 hm0
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  intro a
  refine ⟨φ0 a, ?_⟩
  have hmem : a - algebraMap K A (φ0 a) ∈ Ideal.jacobson (⊥ : Ideal A) := by
    refine Ideal.mem_sInf.mpr fun m hm' => ?_
    have hm : m.IsMaximal := hm'.2
    obtain ⟨φ, hφ⟩ := hpt m hm
    apply hφ
    rw [Subsingleton.elim φ φ0]
    simp
  rw [← Ideal.radical_eq_jacobson] at hmem
  obtain ⟨n, hn⟩ := hmem
  have := IsReduced.eq_zero _ ⟨n, (Submodule.mem_bot A).mp hn⟩
  exact (sub_eq_zero.mp this).symm

end Scheme

attribute [local instance] isCorepresentable_PGL2

/-- The radical of `PGL₂` over `ℚ̄` is trivial: a smooth connected normal solvable subgroup `N` has
solvable normal image in `SO(q)(L)`, `L = ℚ̄̄`, hence trivial `L`-points, hence (Nullstellensatz,
`N` smooth and connected) `O(N) = ℚ̄`. -/
theorem radical_trivial (N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure ℚ) PGL2))
    (hN : IsSolvable N.group) (R : CommAlgCat.{0} (AlgebraicClosure ℚ)) :
    (N.ι.app R).hom.range = ⊥ := by
  set K := AlgebraicClosure ℚ
  set Lc := CommAlgCat.of K (AlgebraicClosure K)
  have hsolv := isSolvable_points hN
  set M := (N.ι.app Lc).hom.range
  have : M.Normal := N.normal Lc
  have hM : Group.IsSolvable M :=
    Group.isSolvable_of_surjective (f := (N.ι.app Lc).hom.rangeRestrict)
      (MonoidHom.rangeRestrict_surjective _)
  have hbot : M = ⊥ := @eq_bot_of_isSolvable (AlgebraicClosure K) _ _ _ M this hM
  have hinj := injective_of_isClosedEmbedding N.ι N.isClosedEmbedding Lc
  have hsub : Subsingleton (N.group.obj Lc) := ⟨fun p q => hinj (by
    have hp : (N.ι.app Lc).hom p ∈ M := ⟨p, rfl⟩
    have hq : (N.ι.app Lc).hom q ∈ M := ⟨q, rfl⟩
    rw [hbot] at hp hq
    rw [Subgroup.mem_bot.mp hp, Subgroup.mem_bot.mp hq])⟩
  set e := (N.group ⋙ forget GrpCat).corepresentableBy
  set A := (N.group ⋙ forget GrpCat).coreprX
  have hs := N.isSmooth
  have : Algebra.FiniteType K A := hs.1
  have : Algebra.IsGeometricallyReduced K A := hs.2
  have : IsReduced A := Algebra.isReduced_of_isGeometricallyReduced K
  have : Nontrivial A := by
    have hc : ConnectedSpace (PrimeSpectrum A) := N.isConnected
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp hc.toNonempty
  have hsub' : Subsingleton (A →ₐ[K] K) := ⟨fun f g => by
    have h := e.homEquiv.injective (Subsingleton.elim (α := N.group.obj Lc)
      (e.homEquiv (CommAlgCat.ofHom ((Algebra.ofId K (AlgebraicClosure K)).comp f)))
      (e.homEquiv (CommAlgCat.ofHom ((Algebra.ofId K (AlgebraicClosure K)).comp g))))
    ext a
    exact (algebraMap K (AlgebraicClosure K)).injective (congrArg (fun k => k.hom a) h)⟩
  have hsurj := surjective_of_subsingleton A hsub'
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  rintro _ ⟨p, rfl⟩
  have hp : p = 1 := by
    obtain ⟨φ, rfl⟩ := e.homEquiv.surjective p
    obtain ⟨ψ, hψ⟩ := e.homEquiv.surjective (1 : N.group.obj R)
    rw [← hψ]
    congr 1
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    obtain ⟨k, rfl⟩ := hsurj a
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [hp, map_one]

section Smooth

open TensorProduct

/-- `ℚ̄`. -/
abbrev Qb := AlgebraicClosure ℚ

/-- `T = ℚ̄ ⊗ O(SO(q))`, with one ring structure. -/
def Tq : Type := Qb ⊗[ℚ] (Pv ⧸ relI)

instance : CommRing Tq := inferInstanceAs (CommRing (Qb ⊗[ℚ] (Pv ⧸ relI)))

instance : Algebra ℚ Tq := inferInstanceAs (Algebra ℚ (Qb ⊗[ℚ] (Pv ⧸ relI)))

/-- `O(SO(q)) → T`. -/
def incR : (Pv ⧸ relI) →ₐ[ℚ] Tq := Algebra.TensorProduct.includeRight

/-- `ℚ̄ → T`. -/
def incL : Qb →+* Tq := Algebra.TensorProduct.includeLeftRingHom

theorem tmul_eq (a : Qb) (b : Pv ⧸ relI) : (a ⊗ₜ[ℚ] b : Qb ⊗[ℚ] (Pv ⧸ relI)) = incL a * incR b :=
  by
  have h := Algebra.TensorProduct.tmul_mul_tmul (R := ℚ) a (1 : Qb) (1 : Pv ⧸ relI) b
  rw [mul_one, one_mul] at h
  exact h.symm

/-- The universal point of `SO(q)` over `T`. -/
def xT : soq Tq := pgl2Corep.homEquiv (Y := CommAlgCat.of ℚ Tq) (CommAlgCat.ofHom incR)

theorem mat_xT (i j : Fin 3) : mat xT i j = incR (Ideal.Quotient.mk relI (MvPolynomial.X (i, j))) :=
  rfl

/-- `T[X][1/p]`, `p` the corner polynomial of the universal point. -/
abbrev Bq := Localization.Away (cornerPoly xT)

/-- `T → T[X][1/p]`. -/
def cB : Tq →+* Bq := (algebraMap Tq[X] Bq).comp Polynomial.C

theorem cB_injective : Function.Injective cB :=
  (IsLocalization.injective Bq (Submonoid.powers_le.mpr (cornerPoly_mem xT))).comp
    Polynomial.C_injective

/-- The generic big cell `ℚ̄[a, b, t, X][1/t]`. -/
abbrev Dq := Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 4) Qb)

/-- The coordinates of the big cell. -/
def vD (i : Fin 4) : Dq := algebraMap (MvPolynomial (Fin 4) Qb) Dq (MvPolynomial.X i)

/-- The unit `t`. -/
def tD : Dqˣ := (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 2 :
  MvPolynomial (Fin 4) Qb)).unit

/-- The generic point `U(-X) L(a) D(t) U(b) L(-X³)`. -/
def gD : soq Dq := uEl (-vD 3) * lEl (vD 0) * dEl tD * uEl (vD 1) * lEl (-(vD 3) ^ 3)

/-- `O(SO(q)) → ℚ̄[a, b, t, X][1/t]`, the generic point. -/
def ψ0 : Pv ⧸ relI →ₐ[ℚ] Dq :=
  Ideal.Quotient.liftₐ relI (MvPolynomial.aeval fun ij => mat gD ij.1 ij.2)
    fun _ hp => kill_of_mem gD hp

/-- `T → ℚ̄[a, b, t, X][1/t]`. -/
def ψT : Tq →+* Dq :=
  (Algebra.TensorProduct.productMap (algebraMap Qb Dq).toRatAlgHom ψ0).toRingHom

/-- The big cell of the universal point over `T[X][1/p]`. -/
def yB : soq Bq := uEl (algebraMap Tq[X] Bq Polynomial.X) * soqMap cB xT *
  lEl (algebraMap Tq[X] Bq Polynomial.X ^ 3)

/-- The corner `p` as a unit. -/
def τB : Bqˣ := (IsLocalization.Away.algebraMap_isUnit (cornerPoly xT)).unit

theorem yB_corner : mat yB 0 0 = τB := corner_eq (algebraMap Tq[X] Bq) xT

/-- The values of `a, b, t, X` in `T[X][1/p]`. -/
def vB : Fin 4 → Bq :=
  ![-(mat yB 1 0) * ((τB⁻¹ : Bqˣ) : Bq),
    -(mat yB 0 1) * ((τB⁻¹ : Bqˣ) : Bq) * (algebraMap ℚ Bq 2⁻¹),
    τB, algebraMap Tq[X] Bq Polynomial.X]

/-- `ℚ̄[a, b, t, X] → T[X][1/p]`. -/
def θ0 : MvPolynomial (Fin 4) Qb →+* Bq :=
  MvPolynomial.eval₂Hom (cB.comp incL) vB

theorem θ0_X (i : Fin 4) : θ0 (MvPolynomial.X i) = vB i := MvPolynomial.eval₂Hom_X' _ _ _

/-- `ℚ̄[a, b, t, X][1/t] → T[X][1/p]`. -/
def θD : Dq →+* Bq :=
  IsLocalization.Away.lift (MvPolynomial.X 2) (g := θ0) (by rw [θ0_X]; simp [vB])

theorem θD_vD (i : Fin 4) : θD (vD i) = vB i := by
  rw [vD, θD, IsLocalization.Away.lift_eq, θ0_X]

theorem θD_gD : soqMap θD gD = soqMap cB xT := by
  have ht : Units.map (θD : Dq →* Bq) tD = τB := Units.ext (by
    rw [Units.coe_map, tD, IsUnit.unit_spec]
    exact θD_vD 2)
  simp only [gD, map_mul, uEl_map, lEl_map, dEl_map, map_neg, map_pow, θD_vD, ht]
  have hy := corner_decomp yB τB yB_corner
  have e : soqMap cB xT = (uEl (algebraMap Tq[X] Bq Polynomial.X))⁻¹ * yB *
      (lEl (algebraMap Tq[X] Bq Polynomial.X ^ 3))⁻¹ := by
    simp only [yB]; group
  rw [e, hy, uEl_inv, lEl_inv]
  simp only [vB, Matrix.cons_val]
  group

theorem θD_ψT (t : Tq) : θD (ψT t) = cB t := by
  have h1 : ∀ a : Qb, θD (algebraMap Qb Dq a) = cB (incL a) := fun a => by
    rw [IsScalarTower.algebraMap_apply Qb (MvPolynomial (Fin 4) Qb) Dq, θD,
      IsLocalization.Away.lift_eq]
    simp [θ0]
  have h2 : θD.toRatAlgHom.comp ψ0 = cB.toRatAlgHom.comp incR := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro ij
    have := congrArg (fun g : soq Bq => mat g ij.1 ij.2) θD_gD
    simp only [mat_soqMap, Matrix.map_apply] at this
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, RingHom.toRatAlgHom_apply]
    exact (congrArg θD (liftₐ_X _ _ ij)).trans this
  induction (t : Qb ⊗[ℚ] (Pv ⧸ relI)) using TensorProduct.induction_on with
  | zero => exact (congrArg θD (map_zero ψT)).trans ((map_zero θD).trans (map_zero cB).symm)
  | add a b ha hb => exact (congrArg θD (map_add ψT a b)).trans ((map_add θD _ _).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add cB a b).symm))
  | tmul a b =>
    have h3 := congrArg (fun f => f b) h2
    simp only [AlgHom.comp_apply, RingHom.toRatAlgHom_apply] at h3
    have e : ψT (a ⊗ₜ b) = algebraMap Qb Dq a * ψ0 b := rfl
    rw [e, map_mul, h1, h3, tmul_eq, map_mul]

theorem isReduced_Tq : IsReduced Tq := by
  have : Function.Injective ψT := fun a b h => cB_injective (by
    rw [← θD_ψT, ← θD_ψT, h])
  exact isReduced_of_injective ψT this

theorem isSmooth_PGL2 : letI := isCorepresentable_PGL2; IsSmooth PGL2 := by
  let e := CommAlgCat.algEquivOfIso pgl2Corep.isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType ℚ (Pv ⧸ relI))) e, ?_⟩
  have : Algebra.IsGeometricallyReduced ℚ (Pv ⧸ relI) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_Tq
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

end Smooth

/-- `PGL₂ ≅ SO(y² + xz)` over `ℚ` is semisimple: smooth, and its radical over `ℚ̄` is trivial. -/
theorem isSemisimple_PGL2 : letI := isCorepresentable_PGL2; AlgebraicGroup.IsSemisimple PGL2 :=
  ⟨isSmooth_PGL2, fun N hN R => radical_trivial N hN R⟩

/-- `PGL₂ ≅ SO(y² + xz)` over `ℚ` is connected: `O(SO(q))` embeds, through `ℚ̄ ⊗ O(SO(q))`, in
the big-cell ring `ℚ̄[a, b, t, X][1/t]`, a domain. -/
theorem isConnected_PGL2 :
    letI := isCorepresentable_PGL2; AlgebraicGeometry.AffineGroupScheme.IsConnected PGL2 := by
  let _ := isCorepresentable_PGL2
  let e := CommAlgCat.algEquivOfIso pgl2Corep.isoCoreprX
  have hψT : Function.Injective ψT := fun a b h => cB_injective (by rw [← θD_ψT, ← θD_ψT, h])
  have hR : Function.Injective incR :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℚ Qb).injective
  have : IsDomain Dq := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero _))
  exact isConnected_of_injective ((ψT.comp incR.toRingHom).comp e.symm.toRingEquiv.toRingHom)
    (hψT.comp (hR.comp e.symm.injective))

section SV2

open ShimuraDatum _root_.AlgebraicGeometry.AffineGroupScheme

/-- The entry `(i, j)` as a regular function on `SO(q)`. -/
def entryFn (i j : Fin 3) : PGL2 ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℚ) where
  app A := TypeCat.ofHom fun (g : (PGL2 ⋙ forget GrpCat).obj A) => (mat (R := A) g i j : A)
  naturality _ _ _ := rfl

theorem mat_image_compact {S : Set (PGL2.obj (CommAlgCat.of ℚ ℂ))}
    (hS : IsCompact (AlgebraicGroup.coordinates PGL2 (.of ℚ ℂ) '' S)) :
    IsCompact ((fun g : PGL2.obj (CommAlgCat.of ℚ ℂ) => mat (R := ℂ) g) '' S) := by
  have hc : Continuous (fun c : (PGL2 ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℚ)) → ℂ =>
      (Matrix.of fun i j => c (entryFn i j) : Matrix (Fin 3) (Fin 3) ℂ)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have := hS.image hc
  convert this using 1
  rw [Set.image_image]
  rfl

/-- `ℝ[xᵢⱼ]/(relations)`. -/
abbrev BR := MvPolynomial (Fin 3 × Fin 3) ℝ ⧸
  relI.map (MvPolynomial.map (algebraMap ℚ ℝ) : Pv →+* MvPolynomial (Fin 3 × Fin 3) ℝ)

/-- `ℚ[xᵢⱼ] → ℝ[xᵢⱼ]/(relations)`. -/
def φR : Pv →+* BR := (Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap ℚ ℝ))

theorem φR_kill : ∀ p ∈ relI, φR p = 0 := fun _ hp =>
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)

/-- The universal real point. -/
def uR : soq BR := soqMk (Xm.map φR) (mem_of_kill _ φR_kill).1 (mem_of_kill _ φR_kill).2

/-- A polynomial presenting the real regular function `f`. -/
def regPolyR (f : (restrictScalarsReal ⋙ PGL2) ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℝ)) :
    MvPolynomial (Fin 3 × Fin 3) ℝ :=
  (Ideal.Quotient.mk_surjective (f.app (CommAlgCat.of ℝ BR) uR)).choose

/-- The real coordinates of a complex matrix. -/
def coordOfR (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ((restrictScalarsReal ⋙ PGL2) ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℝ)) → ℂ :=
  fun f => MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2) (regPolyR f)

theorem continuous_coordOfR : Continuous coordOfR := by
  refine continuous_pi fun f => ?_
  simp only [coordOfR, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun ij => (continuous_id.matrix_elem ij.1 ij.2))

theorem complexCoordinates_eq' (k : soq ℂ) :
    complexCoordinates (restrictScalarsReal ⋙ PGL2) k = coordOfR (mat k) := by
  funext f
  have hker : relI.map (MvPolynomial.map (algebraMap ℚ ℝ) : Pv →+* MvPolynomial (Fin 3 × Fin 3) ℝ)
      ≤ RingHom.ker (MvPolynomial.aeval (R := ℝ) fun ij => mat k ij.1 ij.2) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have := kill_of_mem k hp
    rw [RingHom.mem_ker] at this
    simp only [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact this
  let ev : BR →ₐ[ℝ] ℂ := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun ij => mat k ij.1 ij.2)
    fun a ha => hker ha
  have hk : soqMap ev.toRingHom uR = k := soq_ext (by
    ext i j
    change ev (φR (MvPolynomial.X (i, j))) = mat k i j
    simp only [ev, φR, RingHom.comp_apply, MvPolynomial.map_X]
    exact (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X (R := ℝ) _ _))
  have nat := ConcreteCategory.congr_hom (f.naturality (CommAlgCat.ofHom ev))
    (show ((restrictScalarsReal ⋙ PGL2) ⋙ forget GrpCat).obj (CommAlgCat.of ℝ BR) from uR)
  have hu := (Ideal.Quotient.mk_surjective (f.app (CommAlgCat.of ℝ BR) uR)).choose_spec
  change f.app (CommAlgCat.of ℝ ℂ) k = _
  conv_lhs => rw [← hk]
  refine nat.trans ?_
  change ev (f.app (CommAlgCat.of ℝ BR) uR) = _
  rw [← hu]
  exact Ideal.Quotient.lift_mk _ _ _

theorem sv2_full (h : DeligneHom PGL2) (hh : h ∈ Xplus) : h.SV2 (𝟙 PGL2) := by
  obtain ⟨hc, hk⟩ := sv2_Xplus h hh
  refine ⟨?_, ?_⟩
  · apply NatTrans.ext
    funext A
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro y
    have e := (hc A y).eq
    set g := ((restrictScalarsReal ⋙ PGL2).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom
      (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero))
    change g * (g * y * g⁻¹) * g⁻¹ = y
    calc g * (g * y * g⁻¹) * g⁻¹ = g ^ 2 * y * (g ^ 2)⁻¹ := by rw [pow_two]; group
      _ = y := by rw [e]; group
  · set C : soq ℂ := ((restrictScalarsReal ⋙ PGL2).map
      (CommAlgCat.ofHom (Algebra.ofId ℝ ℂ))).hom (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero))
    convert (mat_image_compact hk).image continuous_coordOfR using 1
    rw [Set.image_image]
    ext c
    simp only [Set.mem_image, SetLike.mem_coe]
    refine exists_congr fun g => and_congr ?_ ?_
    · obtain ⟨g, rfl⟩ : ∃ g0 : soq ℂ, g0 = g := ⟨g, rfl⟩
      have hg : C ^ 2 * g = g * C ^ 2 := (hc (CommAlgCat.of ℝ ℂ) g).eq
      change soqMap (starRingEnd ℂ) g = C * g * C⁻¹ ↔ C * soqMap (starRingEnd ℂ) g * C⁻¹ = g
      constructor
      · intro h1; rw [h1]
        calc C * (C * g * C⁻¹) * C⁻¹ = C ^ 2 * g * (C ^ 2)⁻¹ := by rw [pow_two]; group
          _ = g := by rw [hg]; group
      · intro h1
        have h2 : soqMap (starRingEnd ℂ) g = C⁻¹ * g * C :=
          calc soqMap (starRingEnd ℂ) g = C⁻¹ * (C * soqMap (starRingEnd ℂ) g * C⁻¹) * C := by
                group
            _ = C⁻¹ * g * C := by rw [h1]
        rw [h2]
        calc C⁻¹ * g * C = C⁻¹ * (g * C ^ 2) * C⁻¹ := by rw [pow_two]; group
          _ = C⁻¹ * (C ^ 2 * g) * C⁻¹ := by rw [hg]
          _ = C * g * C⁻¹ := by rw [pow_two]; group
    · exact iff_of_eq (congrArg (· = c) (complexCoordinates_eq' (show soq ℂ from g)))

end SV2

end PGL2Semisimple

open PGL2Semisimple GL2Model in
/-- The connected Shimura datum `(PGL₂, X⁺)`: `G = G^ad = PGL₂ ≅ SO(y² + xz)` over `ℚ`, `X⁺` the
`PGL₂(ℝ)⁺`-conjugacy class of `h₀(a + bi) = Ad [[a, -b], [b, a]]`, the `diag(1, -1)`-conjugate
component of Milne's `X⁺` (see `GL2Model.h₀`).
See more: Milne, *Introduction to Shimura varieties*, Example 4.5 and Definition 4.22.
Catalogue: nt-def-connected-shimura-datum. -/
def pgl2Datum : ShimuraDatum.ConnectedShimuraDatum where
  G := PGL2
  corepresentable := isCorepresentable_PGL2
  isSemisimple := isSemisimple_PGL2
  isConnected := isConnected_PGL2
  Gad := PGL2
  ad := 𝟙 PGL2
  isAdjointQuotient := isAdjointQuotient_id
  X := Xplus
  exists_eq_orbit := ⟨h₀, rfl⟩
  sv1 := sv1_Xplus
  sv2 := sv2_full
  sv3 := sv3_Xplus

open GL2Model in
/-- Test, adjoint form: the datum of Milne's Example 4.5 on `G = G^ad = PGL₂` is the
`PGL₂(ℝ)⁺`-class `Xplus` of `h₀(a + bi) = Ad [[a, -b], [b, a]]` and contains `h₀`. (`Xplus` is the
`diag(1, -1)`-conjugate component of Milne's `X⁺`, whose base point is
`h(a + bi) = [[a, b], [-b, a]] mod ±1`.)
See more: Milne, *Introduction to Shimura varieties*, Example 4.5 and Definition 4.22.
Catalogue: nt-def-connected-shimura-datum. -/
theorem test_pgl2Datum :
    pgl2Datum.G = PGL2 ∧ pgl2Datum.X = Xplus ∧ h₀ ∈ pgl2Datum.X :=
  ⟨rfl, rfl, ⟨(1 : (restrictScalarsReal ⋙ PGL2).obj (CommAlgCat.of ℝ ℝ)), by
    unfold AlgebraicGroup.realIdentityComponent
    exact @mem_connectedComponent _
      (.induced (AlgebraicGroup.coordinates PGL2 (.of ℚ ℝ)) inferInstance) _,
    fun A s => by simp only [map_one, one_mul, inv_one, mul_one]⟩⟩

open GL2Model PGL2Semisimple in
/-- SV2 is on the twisted real form: for `pgl2Datum` the untwisted real form
`PGL₂(ℝ) = {g ∈ PGL₂(ℂ) | ḡ = g}` is not compact (its points `uEl x`, `x ∈ ℝ`, have the unbounded
entry `-2x`), whereas SV2 makes the `h(i)`-twisted form `SO(3)` compact.
See more: Milne, *Introduction to Shimura varieties*, Example 4.5 and Definition 4.22.
Catalogue: nt-def-connected-shimura-datum. -/
theorem not_isCompact_untwistedRealForm_pgl2Datum :
    ¬ IsCompact (AlgebraicGroup.coordinates pgl2Datum.Gad (.of ℚ ℂ) ''
      {g | (pgl2Datum.Gad.map (CommAlgCat.ofHom (starRingEnd ℂ).toRatAlgHom)).hom g = g}) := by
  intro hK
  have hM := (mat_image_compact hK).image (continuous_id.matrix_elem 0 1)
  obtain ⟨r, hr⟩ := hM.isBounded.subset_closedBall 0
  set x : ℝ := |r| + 1
  have hmem : uEl (x : ℂ) ∈ {g : PGL2.obj (CommAlgCat.of ℚ ℂ) |
      (pgl2Datum.Gad.map (CommAlgCat.ofHom (starRingEnd ℂ).toRatAlgHom)).hom g = g} := by
    change soqMap (starRingEnd ℂ) (uEl (x : ℂ)) = uEl (x : ℂ)
    rw [uEl_map, Complex.conj_ofReal]
  have h : ‖mat (uEl (x : ℂ)) 0 1‖ ≤ r :=
    mem_closedBall_zero_iff.1 (hr ⟨_, ⟨uEl (x : ℂ), hmem, rfl⟩, rfl⟩)
  have e : ‖mat (uEl (x : ℂ)) 0 1‖ = 2 * x := by
    have hx : (0 : ℝ) ≤ x := by positivity
    simp [uEl, Um, Complex.norm_real, abs_of_nonneg hx]
  rw [e] at h
  have := le_abs_self r
  have := abs_nonneg r
  simp only [x] at h
  linarith

end ShimuraDatum.ConnectedDatumSanity
