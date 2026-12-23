import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSection
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.DerivedGeometry.EtaleLift.FreeModuleMaps
import Canon.Lemmas.DerivedGeometry.EtaleLift.UniversalDerivation
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# With a projective cotangent complex derivations into connected modules are the zero section

Let a map `f` of animated algebras have a cotangent complex with finitely generated projective
module.  A map out of this module into a connected module factors through a zero module, so in
the prism of a derivation of `f` into a connected module the derivation and the zero section
agree, and likewise for every map equivalent to `f`.

## Main results

* `DerivedGeometry.animatedModules.exists_compStruct_through_zero`: the factorisation.
* `DerivedGeometry.Cotangent.sectionsAgree_of_isFiniteProjective`: the sections agree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat SimplicialCategory

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- A factorisation of the class of an edge of a full simplicial subset in the ambient
quasicategory is one in the subset. -/
theorem exists_compStruct_of_comp_ι [Quasicategory X]
    {a b c : (fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge a c) (x : homotopyObj a.1 ⟶ homotopyObj b.1)
    (y : homotopyObj b.1 ⟶ homotopyObj c.1)
    (h : x ≫ y = homotopyHom (e.map (fullSubcomplex X P).ι)) :
    ∃ (v : SSet.Edge a b) (w : SSet.Edge b c), Nonempty (SSet.Edge.CompStruct v w e) := by
  obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq x
  obtain ⟨w, rfl⟩ := TwoCells.exists_homMk_eq y
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff v w (e.map (fullSubcomplex X P).ι)).2 h
  have hs : s.simplex ∈ (fullSubcomplex X P).obj (op ⦋2⦌) := by
    intro t
    obtain ⟨j, rfl⟩ : ∃ j, t = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero t⟩
    have face : ∀ (i : Fin 2) (l : Fin 3), l.succAbove (i.succAbove 0) = j →
        X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op s.simplex = X.δ i (X.δ l s.simplex) := by
      intro i l hil
      rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ j =
          SimplexCategory.δ i ≫ SimplexCategory.δ l from by
        ext m; fin_cases m; exact (congrArg Fin.val hil).symm]
      exact Functor.map_comp_apply X (SimplexCategory.δ l).op (SimplexCategory.δ i).op _
    fin_cases j
    · rw [face 1 2 rfl, s.d₂, v.src_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 a.2
    · rw [face 0 2 rfl, s.d₂, v.tgt_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 b.2
    · rw [face 0 0 rfl, s.d₀, w.tgt_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 c.2
  exact ⟨edgeOfFullSubcomplex v, edgeOfFullSubcomplex w,
    ⟨SSet.Edge.CompStruct.mk ⟨s.simplex, hs⟩ (Subtype.ext s.d₂) (Subtype.ext s.d₀)
      (Subtype.ext s.d₁)⟩⟩

/-- The vertex of the map at a vertex is that vertex. -/
theorem mapVertex_homOfVertex {K D : SSet.{u}} (v : ((ihom K).obj D) _⦋0⦌) :
    MapEdge.mapVertex (SSet.homOfVertex v) = v := by
  refine Eq.trans ?_ (diagramVertex_homOfVertex_eq v)
  apply Functor.functorHom_ext
  intro d p
  rfl

end InfinityCat

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Restriction along a composite is restriction along the factors. -/
theorem opIndexMap_comp {C D E : Type} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (F : C ⥤ D) (G : D ⥤ E) : opIndexMap.{u} (F ⋙ G) = opIndexMap F ≫ opIndexMap G :=
  rfl

variable {k : Type u} [CommRing k]

namespace animatedModules

open PolynomialModuleCat

/-- The components of a pair at a pair are those of its space of values. -/
theorem subsingleton_components_iff (X : (animatedModules k) _⦋0⦌) (P : PolynomialModuleCat k) :
    Subsingleton ((animatedModules.components X).obj (op P)) ↔
      Subsingleton (π₀ (spaceAt (SSet.homOfVertex X.1) P)) := by
  rw [animatedModules.components, ← SSet.diagramVertex_homOfVertex_eq X.1,
    componentsOfVertex_diagramVertex, SSet.homOfVertex_diagramVertex_eq]
  exact Iff.rfl

/-- Pairs with an invertible edge between them have the same components. -/
theorem nonempty_components_iso {X Y : (animatedModules k) _⦋0⦌} (e : SSet.Edge X Y)
    (he : (animatedModules k).IsInvertibleEdge e.edge) :
    Nonempty (animatedModules.components X ≅ animatedModules.components Y) := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨I⟩ := he
  exact ⟨
    { hom := Cotangent.componentsMap (SSet.Edge.mk e rfl rfl)
      inv := Cotangent.componentsMap I.inv
      hom_inv_id := (Cotangent.componentsMap_comp I.homInvId).trans (Cotangent.componentsMap_id _)
      inv_hom_id := (Cotangent.componentsMap_comp I.invHomId).trans
        (Cotangent.componentsMap_id _) }⟩

/-- The functor of a free module is the restriction of that of the algebra. -/
theorem homOfVertex_free (m : ℕ) (B : (animatedAlgebras k) _⦋0⦌) :
    SSet.homOfVertex (free m B).1 = opIndexMap (coordinates k m) ≫ SSet.homOfVertex B.1 :=
  SSet.homOfVertex_pre_app_vertex _ _

/-- The zero module over an algebra is zero. -/
theorem isZero_zeroSection (A : (animatedAlgebras k) _⦋0⦌) :
    IsZero ((Cotangent.zeroSection k).app _ A) := by
  have h : (animatedModules.toAlgebra k).app _ ((Cotangent.zeroSection k).app _ A) = A := by
    rw [← NatTrans.comp_app_apply, Cotangent.zeroSection_toAlgebra]
    rfl
  have e : overSelf ((Cotangent.zeroSection k).app _ A) = Cotangent.zeroObject
      ((animatedModules.toAlgebra k).app _ ((Cotangent.zeroSection k).app _ A)) :=
    Subtype.ext (congrArg ((Cotangent.zeroSection k).app _) h.symm)
  rw [IsZero, e]
  exact Cotangent.isZeroVertex_zeroObject _

/-- A map from a finitely generated projective module to a connected module factors through a
zero module. -/
theorem exists_compStruct_through_zero {X Y : (animatedModules k) _⦋0⦌}
    (hX : IsFiniteProjective X) (e : SSet.Edge X Y)
    (hY : Subsingleton ((animatedModules.components Y).obj
      (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) :
    ∃ (Z : (animatedModules k) _⦋0⦌) (v : SSet.Edge X Z) (w : SSet.Edge Z Y),
      IsZero Z ∧ Nonempty (SSet.Edge.CompStruct v w e) := by
  obtain ⟨m, i, r, ⟨t⟩⟩ := hX
  let B := (animatedModules.toAlgebra k).app _ X
  let Z := (Cotangent.zeroSection k).app _ ((animatedModules.toAlgebra k).app _ Y)
  let i' : SSet.Edge X (free m B) := Cotangent.pairEdge i
  let r' : SSet.Edge (free m B) X := Cotangent.pairEdge r
  have key : ∀ {x y z : ((ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
      (f g h : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u})
      (_ : MapEdge.mapVertex f = x) (_ : MapEdge.mapVertex g = y) (_ : MapEdge.mapVertex h = z)
      (_ : ∀ φ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
          (sHom (opIndex (PolynomialModuleCat k)) SSet.infinityCategoryOfSpaces.{u}))
          (MapEdge.mapVertex f) ⟶ Truncated.HomotopyCategory.mk (MapEdge.mapVertex h),
        ∃ (a : _ ⟶ Truncated.HomotopyCategory.mk (MapEdge.mapVertex g)) (b : _ ⟶ _), φ = a ≫ b)
      (φ : homotopyObj x ⟶ homotopyObj z),
      ∃ (a : homotopyObj x ⟶ homotopyObj y) (b : homotopyObj y ⟶ homotopyObj z), φ = a ≫ b := by
    rintro _ _ _ f g h rfl rfl rfl H φ
    exact H φ
  obtain ⟨a, b, hab⟩ := key (opIndexMap (coordinates k m) ≫ SSet.homOfVertex B.1)
    (opIndexMap (Cotangent.algebraPart k ⋙ zeroModule k) ≫ SSet.homOfVertex Y.1)
    (SSet.homOfVertex Y.1)
    ((congrArg MapEdge.mapVertex (homOfVertex_free m B).symm).trans (mapVertex_homOfVertex _))
    ((congrArg MapEdge.mapVertex ((homOfVertex_zeroSection _).trans ((congrArg
      (opIndexMap (Cotangent.algebraPart k) ≫ ·) (homOfVertex_toAlgebra k Y)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.homOfVertex Y.1)
          (opIndexMap_comp _ _).symm)))).symm).trans (mapVertex_homOfVertex _) : _ = Z.1)
    (mapVertex_homOfVertex Y.1)
    (fun φ => by
      obtain ⟨a, ha⟩ := exists_comp_through_algebraPart m
        ((vertex_mem_fullSubcomplex_iff _).1 B.2).1 ((vertex_mem_fullSubcomplex_iff _).1 Y.2)
        ((subsingleton_components_iff Y _).1 hY) φ
      exact ⟨a, _, ha⟩)
    (homotopyHom (r'.map (animatedModules.ι k)) ≫ homotopyHom (e.map (animatedModules.ι k)))
  have hir : homotopyHom (i'.map (animatedModules.ι k)) ≫
      homotopyHom (r'.map (animatedModules.ι k)) = 𝟙 _ :=
    (Truncated.HomotopyCategory.homMk_comp_homMk
      ((Cotangent.pairTriangle t).map (animatedModules.ι k)).toTruncated).trans
        (Truncated.HomotopyCategory.homMk_id _)
  obtain ⟨v, w, hvw⟩ := exists_compStruct_of_comp_ι e
    (homotopyHom (i'.map (animatedModules.ι k)) ≫ a) b (by
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hab.symm).trans
        (Category.assoc _ _ _).symm)).trans ?_
      exact (congrArg (· ≫ _) hir).trans (Category.id_comp _))
  exact ⟨Z, v, w, isZero_zeroSection _, hvw⟩

end animatedModules

namespace Cotangent

open Prism

variable {f f' : (animatedAlgebraMaps k) _⦋0⦌}

/-- If a map has a cotangent complex with finitely generated projective module, then in every
rigid object under its triangle with a connected module the sections agree. -/
theorem sectionsAgree_of_isFiniteProjective_self {d : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d)
    (hp : animatedModules.IsFiniteProjective (derivationsOf.pair d))
    (r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) (hr : IsRigid r)
    (h₁ : Subsingleton ((animatedModules.components (SSet.yonedaEquiv (pairOf r))).obj
      (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) :
    SectionsAgree (diagramAt r) := by
  obtain ⟨E, hend, hE⟩ := exists_edge_to_rigid hd r hr
  let p := InfinityCat.underObjects.base (squareZeroTriangle k)
    (SSet.diagramVertex (topTriangle f))
  have hp' : SSet.leftFibrations p := InfinityCat.underObjects.leftFibrations_base _ _
  let e := SSet.yonedaEquiv E
  have he₁ : (animatedModules k).δ 1 (p.app _ e) = derivationsOf.pair d := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans hE
  have he₀ : (animatedModules k).δ 0 (p.app _ e) = SSet.yonedaEquiv (pairOf r) := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hend]
    exact congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm
  obtain ⟨Z, v, w, hZ, ⟨t⟩⟩ :=
    animatedModules.exists_compStruct_through_zero hp (SSet.Edge.mk (p.app _ e) he₁ he₀) h₁
  obtain ⟨l, hl₁, hlv⟩ := hp'.exists_lift_edge ((trianglesUnder f).δ 1 e) v.edge (by
    rw [v.src_eq, ← he₁, SSet.δ_naturality_apply])
  obtain ⟨T, hT₂, hT₁, hTp⟩ := (hp'.isCoCartesianEdge l).exists_two_simplex e hl₁.symm t.simplex
    (t.d₂.trans hlv.symm) t.d₁
  let F : (Δ[1] : SSet.{u + 1}) ⟶ trianglesUnder f :=
    SSet.yonedaEquiv.symm ((trianglesUnder f).δ 0 T)
  have hF₀ : SSet.stdSimplex.δ 0 ≫ F = r := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← hend,
      SSet.stdSimplex.yonedaEquiv_δ_comp]
    change _ = (trianglesUnder f).δ 0 e
    rw [← hT₁]
    exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl T).symm
  rw [← hF₀]
  refine sectionsAgree_of_edge F (sectionsAgree_of_pair_isZero _ ?_)
  have hF₁ : SSet.yonedaEquiv (pairOf (SSet.stdSimplex.δ 1 ≫ F)) = Z := by
    rw [pairOf, SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      SSet.δ_naturality_apply, SSet.δ_naturality_apply]
    change (animatedModules k).δ 1 ((animatedModules k).δ 0 (p.app _ T)) = Z
    rw [hTp, t.d₀, w.src_eq]
  rw [hF₁]
  exact hZ

/-- **If a map has a cotangent complex with finitely generated projective module, then in every
rigid object under the triangle of an equivalent map with a connected module the sections
agree.** -/
theorem sectionsAgree_of_isFiniteProjective {d : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d)
    (hp : animatedModules.IsFiniteProjective (derivationsOf.pair d)) (s : SSet.Edge f f')
    (hs : (animatedAlgebraMaps k).IsInvertibleEdge s.edge)
    (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f') (he : IsRigid e)
    (h₁ : Subsingleton ((animatedModules.components (SSet.yonedaEquiv (pairOf e))).obj
      (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) :
    SectionsAgree (diagramAt e) := by
  refine sectionsAgree_of_rigid s hs e he fun r hr ε hε => ?_
  obtain ⟨i⟩ := animatedModules.nonempty_components_iso ε hε
  exact sectionsAgree_of_isFiniteProjective_self hd hp r hr
    (((i.app (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))).toEquiv).symm.injective.subsingleton)

end Cotangent

end DerivedGeometry

end
