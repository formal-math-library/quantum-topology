import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.AlgebraicGeometry.Shimura.CanonicalModel
import Canon.AlgebraicGeometry.Shimura.Datum.Axioms

universe u

noncomputable section

open CategoryTheory

namespace AlgebraicGroup

/-- The structural diagram of a (reductive) group `G`: the adjoint quotient `π : G → G^ad = G/Z`
and the torus quotient `ν : G → T = G/G^der`; with `G^der = ker ν` and `Z = Z(G)` these give the
column `G^der → G → G^ad`, the row `Z → G → T` and the diagonals `G^der → G^ad`, `Z → T`.
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
structure StructuralDiagram {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) where
  /-- The adjoint group `G^ad`. -/
  Gad : CommAlgCat.{u} F ⥤ GrpCat.{u}
  /-- The quotient `π : G → G^ad`. -/
  ad : G ⟶ Gad
  /-- `π` is the quotient by the centre `Z`. -/
  isAdjointQuotient : IsAdjointQuotient ad
  /-- The torus `T = G/G^der`. -/
  T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}
  /-- The quotient `ν : G → T`. -/
  toTorus : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat
  /-- `ν` is initial among maps from `G` to tori. -/
  isQuotientByDerivedGroup : IsQuotientByDerivedGroup toTorus

namespace StructuralDiagram

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} (D : StructuralDiagram G)
  (R : CommAlgCat.{u} F)

/-- The derived group `G^der(R) = ker (ν : G(R) → T(R))`.
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def derivedGroup : Subgroup (G.obj R) :=
  (D.toTorus.app R).hom.ker

/-- The intersection `(Z ∩ G^der)(R)` of the centre and the derived group.
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def centerInfDerived : Subgroup (G.obj R) :=
  center G R ⊓ D.derivedGroup R

/-- The map `Z(R) × G^der(R) → G(R)`, `(z, g) ↦ zg`, of (30): a homomorphism since `Z` is central.
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def mulCenterDerived : ↥(center G R) × ↥(D.derivedGroup R) →* G.obj R where
  toFun x := x.1 * x.2
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, mul_one]
  map_mul' x y := by
    have hc : Commute (y.1 : G.obj R) x.2 := by
      have h := y.1.2.2 R (𝟙 R) x.2 trivial
      rwa [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] at h
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (y.1 : G.obj R), hc.eq, mul_assoc]

/-- The map `(Z ∩ G^der)(R) → Z(R) × G^der(R)`, `z ↦ (z, z⁻¹)`, of (30).
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def centerInfDerivedToProd :
    ↥(D.centerInfDerived R) →* ↥(center G R) × ↥(D.derivedGroup R) where
  toFun z := (⟨z, (Subgroup.mem_inf.1 z.2).1⟩,
    ⟨(z : G.obj R)⁻¹, (D.derivedGroup R).inv_mem (Subgroup.mem_inf.1 z.2).2⟩)
  map_one' := by ext <;> simp only [OneMemClass.coe_one, inv_one, Prod.fst_one, Prod.snd_one]
  map_mul' x y := by
    have hc : Commute (x : G.obj R) y := by
      have h := (Subgroup.mem_inf.1 x.2).1.2 R (𝟙 R) y trivial
      rwa [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] at h
    ext <;> simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, hc.mul_inv]

/-- The diagonal `G^der(R) → G^ad(R)`, the restriction of `π` (an isogeny, kernel `Z ∩ G^der`).
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def derivedToAdjoint : ↥(D.derivedGroup R) →* D.Gad.obj R :=
  (D.ad.app R).hom.comp (D.derivedGroup R).subtype

/-- The diagonal `Z(R) → T(R)`, the restriction of `ν` (an isogeny, kernel `Z ∩ G^der`).
See more: Milne, *Introduction to Shimura varieties*, p. 53, prose (preceding equation (30)).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.1, p. 126.
Catalogue: nt-con-structural-diagram-and-exact-sequence-attached-to-a-reductiv. -/
def centerToTorus : ↥(center G R) →* (D.T ⋙ forget₂ CommGrpCat GrpCat).obj R :=
  (D.toTorus.app R).hom.comp (center G R).subtype

end StructuralDiagram

/-- The coordinates `(f(g))_f` of `g ∈ G(R)`, `f` running over the regular functions of `G` (the
natural maps `G(-) → (-)`);
See more: Milne, *Introduction to Shimura varieties*, Definition 4.22.
Catalogue: nt-def-connected-shimura-datum. -/
def coordinates {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (R : CommAlgCat.{u} k) (g : G.obj R) : (G ⋙ forget GrpCat ⟶ forget (CommAlgCat.{u} k)) → R :=
  fun f => f.app R g

/-- `G(ℝ)^+`: the identity component of `G(ℝ)` for the topology of the coordinates.
See more: Milne, *Introduction to Shimura varieties*, Definition 4.22.
Catalogue: nt-def-connected-shimura-datum. -/
def realIdentityComponent (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) : Set (G.obj (.of ℚ ℝ)) :=
  @connectedComponent _ (.induced (coordinates G (.of ℚ ℝ)) inferInstance) 1

end AlgebraicGroup

namespace ShimuraDatum

/-- A connected Shimura datum `(G, X⁺)`: an affine semisimple group `G` over `ℚ`, connected as
Milne requires of semisimple groups (p. 3; `IsSemisimple` alone admits disconnected `G`), with
adjoint quotient `G → G^ad` and a `G^ad(ℝ)^+`-conjugacy class `X⁺` of `h : 𝕊 → G^ad_ℝ`
satisfying SV1 (only `z/z̄`, `1`, `z̄/z` occur in `Ad ∘ h` on `Lie(G^ad)_ℂ`), SV2 (`ad h(i)` is a
Cartan involution of `G^ad_ℝ`) and SV3 (no `ℚ`-factor of `G^ad` on which `h` is trivial).
See more: Milne, *Introduction to Shimura varieties*, Definition 4.22, p. 51.
See more: Milne, *Introduction to Shimura varieties*, p. 3, prose (semisimple groups are connected).
See more: Milne, *Introduction to Shimura varieties*, Definition 4.4, p. 44.
See more: Clay Math. Proc. 4 (Milne), Definition 4.22, p. 302.
See more: Clay Math. Proc. 4 (Milne), Definition 4.4, p. 297.
Catalogue: nt-def-connected-shimura-datum. -/
structure ConnectedShimuraDatum where
  /-- The group `G`. -/
  G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}
  /-- `G` is affine. -/
  corepresentable : (G ⋙ forget GrpCat).IsCorepresentable
  /-- `G` is semisimple. -/
  isSemisimple : letI := corepresentable; AlgebraicGroup.IsSemisimple G
  /-- `G` is connected (Milne, p. 3: semisimple groups are connected). -/
  isConnected : letI := corepresentable; AlgebraicGeometry.AffineGroupScheme.IsConnected G
  /-- The adjoint group `G^ad`. -/
  Gad : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}
  /-- The quotient `G → G^ad`. -/
  ad : G ⟶ Gad
  /-- `ad` is the quotient by the centre. -/
  isAdjointQuotient : AlgebraicGroup.IsAdjointQuotient ad
  /-- The set `X⁺` of homomorphisms `h : 𝕊 → G^ad_ℝ`. -/
  X : Set (DeligneHom Gad)
  /-- `X⁺` is the `G^ad(ℝ)^+`-conjugacy class of some `h₀`. -/
  exists_eq_orbit : ∃ h₀ : DeligneHom Gad, X = {h | ∃ g ∈ AlgebraicGroup.realIdentityComponent Gad,
    ∀ (A : CommAlgCat.{0} ℝ) s, (h.hom.app A).hom s =
      ((restrictScalarsReal ⋙ Gad).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g *
        (h₀.hom.app A).hom s *
          (((restrictScalarsReal ⋙ Gad).map (CommAlgCat.ofHom (Algebra.ofId ℝ A))).hom g)⁻¹}
  /-- SV1: `Lie(G^ad)_ℂ` is the product of the weight spaces for `z/z̄`, `1`, `z̄/z`. -/
  sv1 : ∀ h ∈ X, h.SV1
  /-- SV2: `ad h(i)` is a Cartan involution of `G^ad_ℝ`. -/
  sv2 : ∀ h ∈ X, h.SV2 (𝟙 Gad)
  /-- SV3: an affine fppf quotient `π : G^ad → H` with `π ∘ h = 1` is trivial. -/
  sv3 : ∀ h ∈ X, h.SV3 (𝟙 Gad)

end ShimuraDatum
