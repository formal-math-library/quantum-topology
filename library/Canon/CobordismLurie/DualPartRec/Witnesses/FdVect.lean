import Canon.CobordismLow.DimensionOne.Sanity
import Canon.CobordismLurie.DualPartRec
import Canon.CobordismLurie.RecursiveAdjoints.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.GammaMono
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.Strictification

/-!
# The finite-dimensional vector spaces are the part with duals of the vector spaces

A functor from a category with duals into the vector spaces takes dualizable, hence
finite-dimensional, values, and the finite-dimensional vector spaces are a union of path
components in every level of the vector spaces. So every such functor factors through them,
uniquely.

## Main results

* `CobordismLurie.DualPartRecWitnesses.isIso_postcomp_of_componentInclusion`
* `CobordismLurie.DualPartRecWitnesses.isDualizable_evalAt`
* `CobordismLurie.DualPartRecWitnesses.isDualPartRec_fdVectIncl`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)

universe u

namespace CobordismLurie.DualPartRecWitnesses

section Coherent

variable {D : Type} [SmallCategory D] {F G' G : D ⥤ SSet.{u}} {β : G' ⟶ G}

/-- If the values of all coherent transformations lie in the image of a levelwise inclusion of
path components, composition with it is an isomorphism. -/
theorem isIso_postcomp_of_componentInclusion (hβ : ∀ d, IsComponentInclusion (β.app d))
    (h : ∀ (Z : (coherentNat F G) _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈ Set.range ((β.app d).app (op ⦋0⦌))) :
    IsIso (coherentNat.postcomp F β) := by
  have huniv : ∀ k (σ : ComposableArrows D k)
      (z : (F.obj σ.left ⊗ Δ[k] ⊗ coherentNat F G) _⦋0⦌),
      (coherentNat.universal F G k σ).app (op ⦋0⦌) z ∈
        Set.range ((β.app σ.right).app (op ⦋0⦌)) := by
    rintro k σ ⟨a, t, Z⟩
    let last : (Δ[k] : SSet.{u}) _⦋0⦌ := (SSet.stdSimplex.map
      (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k))).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
    let g : Δ[k] ⟶ G.obj σ.right :=
      lift (SSet.const a) (lift (𝟙 _) (SSet.const Z)) ≫ coherentNat.universal F G k σ
    have hg : ∀ s, g.app (op ⦋0⦌) s =
        (coherentNat.universal F G k σ).app (op ⦋0⦌) (a, s, Z) := fun s => by
      change (coherentNat.universal F G k σ).app (op ⦋0⦌)
        ((SSet.const (X := Δ[k]) a).app (op ⦋0⦌) s, s,
          (SSet.const (X := Δ[k]) Z).app (op ⦋0⦌) s) = _
      rw [HigherCat.const_app_vertex, HigherCat.const_app_vertex]
    have hconn : SSet.π₀.mk t = SSet.π₀.mk last := by
      have e : ∀ s : (Δ[k] : SSet.{u}) _⦋0⦌, ∃ i,
          vertex (K := (Δ[k] : SSet.{u})) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) i = s :=
        fun s => ⟨SSet.stdSimplex.obj₀Equiv s,
          SSet.stdSimplex.obj₀Equiv.injective rfl⟩
      obtain ⟨i, hi⟩ := e t
      obtain ⟨j, hj⟩ := e last
      rw [← hi, ← hj]
      exact π₀_mk_vertex_eq _ i j
    have hpath := congrArg (SSet.mapπ₀ g) hconn
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hg, hg] at hpath
    refine ((hβ σ.right).mem_range_of_π₀_eq hpath).2 ?_
    have hlast := congrArg (fun q => q.app (op ⦋0⦌) Z)
      ((coherentNat.universal_isCoherent F G).lift_const_last σ a)
    have hZ : (coherentNat.universal F G k σ).app (op ⦋0⦌) (a, last, Z) =
        (coherentNat.evalAt σ.right ((F.map σ.hom).app _ a)).app (op ⦋0⦌) Z := by
      rw [← coherentNat.universal_evalAt]
      change (coherentNat.universal F G k σ).app (op ⦋0⦌)
        ((SSet.const (X := Δ[k] ⊗ coherentNat F G) a).app (op ⦋0⦌)
            ((SSet.const (X := coherentNat F G) last).app (op ⦋0⦌) Z, Z),
          (SSet.const (X := coherentNat F G) last).app (op ⦋0⦌) Z, Z) = _ at hlast
      rw [HigherCat.const_app_vertex] at hlast
      refine Eq.trans ?_ hlast
      refine congrArg (fun w => (coherentNat.universal F G k σ).app (op ⦋0⦌) (w, last, Z)) ?_
      exact (HigherCat.const_app_vertex (Z := F.obj σ.left) (K := Δ[k] ⊗ coherentNat F G) a
        (last, Z)).symm
    rw [hZ]
    exact h Z σ.right _
  have hmem : ∀ (q : SimplexCategory) (φ : (coherentNat F G).obj (op q)) k
      (σ : ComposableArrows D k) (z : (F.obj σ.left ⊗ Δ[k] ⊗ SSet.stdSimplex.obj q) _⦋0⦌),
      (φ.1 k σ).app (op ⦋0⦌) z ∈ Set.range ((β.app σ.right).app (op ⦋0⦌)) := by
    rintro q φ k σ ⟨a, t, v⟩
    obtain ⟨y, hy⟩ := huniv k σ
      (a, t, (coherentNat F G).map (SSet.stdSimplex.objEquiv v).op φ)
    refine ⟨y, hy.trans (congrArg ((φ.1 k σ).app (op ⦋0⦌)) (Prod.ext rfl (Prod.ext rfl ?_)))⟩
    change SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌ ≫ SSet.stdSimplex.objEquiv v) = v
    rw [Category.id_comp, Equiv.symm_apply_apply]
  have : ∀ Δ, IsIso ((coherentNat.postcomp F β).app Δ) := fun Δ => by
    rw [isIso_iff_bijective]
    refine ⟨fun φ ψ e => Subtype.ext (funext fun k => funext fun σ => ?_), fun φ => ?_⟩
    · have := (hβ σ.right).mono
      exact (cancel_mono (β.app σ.right)).1 (congrFun (congrFun (congrArg Subtype.val e) k) σ)
    · obtain ⟨q⟩ := Δ
      choose ψ hψ using fun k σ => (hβ σ.right).exists_lift (φ.1 k σ) (hmem q φ k σ)
      refine ⟨⟨ψ, fun l k θ σ => ?_⟩, Subtype.ext (funext fun k => funext fun σ => hψ k σ)⟩
      have := (hβ σ.right).mono
      let τ : ComposableArrows D l := (nerve D).map θ.op σ
      let g : τ.right ⟶ σ.right := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l))))
      have e : (ψ l τ ≫ G'.map g) ≫ β.app σ.right = φ.1 l τ ≫ G.map g := by
        rw [Category.assoc, β.naturality, reassoc_of% hψ l τ]
      apply (cancel_mono (β.app σ.right)).1
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((φ.2 l k θ σ).trans
        ((congrArg (_ ≫ ·) (hψ k σ)).symm.trans (Category.assoc _ _ _).symm)))
  exact NatIso.isIso_of_isIso_app _

end Coherent

section Dualizable

variable {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- The resolution of a symmetric monoidal complete Segal space is symmetric monoidal. -/
theorem isSymmetricMonoidal_resolution (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidal (symmMonoidalFun.resolution C) := by
  have hK : ∀ m k, SSet.KanComplex ((C.obj m).obj k) := fun m k => (hC.2 m).2.1 k.unop
  refine ⟨fun m => ((isCompleteNFoldSegal_iff_of_isWeakEquivalence
    ((symmMonoidalFun.resolutionUnit C).app m)
    (fun k => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C m k) (hK m)
    fun k => inferInstance).1 (hC.2 m)).1, fun m k => ?_⟩
  have := hK (1 : ℕ) k
  refine IsWeakEquivalence.of_comp_left
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C m k) ?_
  have e : ((symmMonoidalFun.resolutionUnit C).app m).app k ≫
      (Limits.Pi.lift fun β : Fin m =>
        ((symmMonoidalFun.resolution C).map (SegalGamma.segalMorphism m β)).app k) =
      (Limits.Pi.lift fun β : Fin m => (C.map (SegalGamma.segalMorphism m β)).app k) ≫
        Limits.Pi.map fun _ : Fin m =>
          ((symmMonoidalFun.resolutionUnit C).app (1 : ℕ)).app k := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π,
      Limits.Pi.lift_π_assoc]
    exact congrArg (fun f => f.app k)
      ((symmMonoidalFun.resolutionUnit C).naturality (SegalGamma.segalMorphism m β)).symm
  rw [e]
  exact (hC.1.2 m k).comp (isWeakEquivalence_pi_map fun _ =>
    symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C _ k)

/-- A homotopy coherent functor into a symmetric monoidal complete Segal space sends dualizable
objects to dualizable objects. -/
theorem isDualizable_evalAt (hA : IsSymmetricMonoidal A) (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun A C).Obj) {p : (A.obj (1 : ℕ)).Obj}
    (h : CobordismLow.IsDualizable hA p) :
    CobordismLow.IsDualizable hC.1
      ((symmMonoidalFun.evalAt C (op (zeroIndex 1)) p).app (op ⦋0⦌) Z) := by
  have hR := isSymmetricMonoidal_resolution hC
  let unit := symmMonoidalFun.resolutionUnit C
  let c := (symmMonoidalFun.evalAt C (op (zeroIndex 1)) p).app (op ⦋0⦌) Z
  have h₁ := CobordismLow.DualLink.isDualizable_objMap hA hR (symmMonoidalFun.strictify Z) h
  have h₂ : CobordismLow.IsDualizable hR (objMap (unit.app (1 : ℕ)) c) :=
    (CobordismLow.nonempty_hasRightDual_hoSymmMonoidal_iff hR
      (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (zeroIndex 1)) p)).1 h₁
  have hdk : IsDwyerKanEquivalence (unit.app (1 : ℕ)) :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun k => (hC.2 _).2.1 k.unop)
      (fun _ => inferInstance)
      fun k => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C _ k
  have hequiv : (hoCat.map (unit.app (1 : ℕ))).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence
      ((hC.1.1 _).1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
      ((hR.1 _).1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)) _ hdk
  let _ := (hoSymmMonoidal hC.1).1
  let _ := (hoSymmMonoidal hC.1).2
  let _ := (hoSymmMonoidal hR).1
  let _ := (hoSymmMonoidal hR).2
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map
    (hoSymmMonoidal_nonempty_comparisons hC.1) hC.1 (hoSymmMonoidal_nonempty_comparisons hR) unit
  let _ : (hoCat.map (unit.app (1 : ℕ))).asEquivalence.functor.Monoidal := b.toMonoidal
  obtain ⟨e⟩ := h₂
  let _ : HasRightDual
      ((hoCat.map (unit.app (1 : ℕ))).asEquivalence.functor.obj (hoCat.mk c)) := by
    change HasRightDual ((hoCat.map (unit.app (1 : ℕ))).obj (hoCat.mk c))
    rw [hoCat.map_obj_mk]
    exact e
  exact ⟨hasRightDualOfEquivalence (hoCat.map (unit.app (1 : ℕ))).asEquivalence.toAdjunction
    (hoCat.mk c)⟩

end Dualizable

section Vect

variable (K : Type u) [Field K]

/-- A simplex of the classification diagram comes from a full subcategory when all objects of
its chains lie in it. -/
theorem mem_range_isoNerveMap_ι {C : Type (u + 1)} [Category.{u} C] (P : ObjectProperty C)
    (a l : SimplexCategoryᵒᵖ) (t : ((isoNerve C).obj a).obj l)
    (h : ∀ i j, P ((t.obj i).of.obj j)) :
    t ∈ Set.range (((isoNerveMap P.ι).app a).app l) := by
  refine ⟨{ obj := fun i => Core.mk (P.lift (t.obj i).of (h i)),
            map := fun {i i'} f => ⟨NatIso.ofComponents
              (fun j => P.isoMk ((t.map f).iso.app j))
              (fun g => P.hom_ext ((t.map f).iso.hom.naturality g))⟩,
            map_id := fun i => ?_, map_comp := fun f g => ?_ }, ?_⟩
  · refine Core.hom_ext ?_
    ext j
    exact congrArg (fun q => q.iso.hom.app j) (t.map_id i)
  · refine Core.hom_ext ?_
    ext j
    exact congrArg (fun q => q.iso.hom.app j) (t.map_comp f g)
  · exact CategoryTheory.Functor.hext (fun _ => rfl)
      fun i i' f => heq_of_eq (Core.hom_ext (by ext j; rfl))

/-- The levels of the inclusion of the finite-dimensional vector spaces are inclusions of path
components. -/
theorem isComponentInclusion_fdVectIncl (m : SegalGamma) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((fdVectIncl K).app m).app k) where
  injective l := isoNerveMap_app_app_injective (TensorFamily.finiteDimensional K (m : ℕ)).ι
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h) (op (k.unop 0)) l
  mem_range {q} s v := by
    rintro ⟨x, hx⟩
    refine mem_range_isoNerveMap_ι (TensorFamily.finiteDimensional K (m : ℕ)) (op (k.unop 0))
      (op ⦋q⦌) s fun i j S => ?_
    have h₀ : Module.Finite K (((s.obj (v.toOrderHom 0)).of.obj j).V S) := by
      have := congrArg (fun w : ComposableArrows _ 0 => (w.obj 0).of.obj j) hx
      exact this ▸ ((x.obj 0).of.obj j).property S
    rcases le_total (v.toOrderHom 0) i with hle | hle
    · exact @Module.Finite.equiv _ _ _ _ _ _ _ _ h₀
        (TensorFamily.appEquiv ((s.map (homOfLE hle)).iso.app j) S)
    · exact @Module.Finite.equiv _ _ _ _ _ _ _ _ h₀
        (TensorFamily.appEquiv ((s.map (homOfLE hle)).iso.app j) S).symm

/-- An object of the vector spaces comes from a finite-dimensional one exactly when its space
is finite-dimensional. -/
theorem mem_range_fdVectIncl_one_iff (c : ((vectGamma K).obj (1 : ℕ)).Obj) :
    c ∈ Set.range ((((fdVectIncl K).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)) ↔
      Module.Finite K (vectGamma.space K c) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ((x.obj 0).of.obj 0).property {1}
  · refine mem_range_isoNerveMap_ι (TensorFamily.finiteDimensional K 1) _ _ c fun i j => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact fun S => TensorFamily.finite_V _ (fun β => by
      rw [← TensorFamily.singleton_one_eq]
      exact h) S

/-- The finite-dimensional vector spaces are the part with duals of the vector spaces in
dimension one. -/
theorem isDualPartRec_fdVectIncl : IsDualPartRec (fdVectIncl K) := by
  refine ⟨⟨_, hasDualsRec_fdVectGamma K⟩, fun D hD hd => ?_⟩
  have hd₁ := (hasDualsRec_one_iff hD).1 hd
  have hC := GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K
  have : IsIso ((funPostcomp D (fdVectIncl K)).app (op (zeroIndex 1))) := by
    show IsIso (coherentNat.postcomp _ (Functor.uncurry.map (fdVectIncl K)))
    refine isIso_postcomp_of_componentInclusion
      (fun d => isComponentInclusion_fdVectIncl K d.1 d.2) fun Z d x => ?_
    obtain ⟨m, k⟩ := d
    refine mem_range_isoNerveMap_ι (TensorFamily.finiteDimensional K (m : ℕ)) _ _ _
      fun i j => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine fun S => TensorFamily.finite_V _ (fun β => ?_) S
    let g : @Quiver.Hom (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) _ (m, k)
        ((1 : ℕ), op (zeroIndex 1)) :=
      ((SegalGamma.segalMorphism m β : @Quiver.Hom SegalGamma _ m (1 : ℕ)),
        (show zeroIndex 1 ⟶ k.unop from fun r => SimplexCategory.const ⦋0⦌ (k.unop r)
          (Subsingleton.elim (0 : Fin 1) r ▸ j)).op)
    have hpath := MonoidalFunSanity.π₀_mk_evalAt_map Z g x
    have hfin : ∀ w, Module.Finite K (vectGamma.space K ((coherentNat.evalAt
        (F := Functor.uncurry.obj D ⊗ (CategoryTheory.Prod.snd SegalGamma
          (Fin 1 → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u + 1} 1).obj (zeroIndex 1)))
        (G := Functor.uncurry.obj (vectGamma K))
        (((1 : ℕ), op (zeroIndex 1)) : SegalGamma × _) w).app (op ⦋0⦌) Z)) := by
      rintro ⟨p, ⟨c⟩⟩
      obtain ⟨f, rfl⟩ := Quot.mk_surjective c
      obtain rfl : f = toZero (zeroIndex 1) := hom_zeroIndex_ext _ _
      exact (CobordismLow.isDualizable_vectGamma_iff K _).1
        (isDualizable_evalAt hD.1 hC Z (hd₁ p))
    have hrange := ((isComponentInclusion_fdVectIncl K (1 : ℕ)
      (op (zeroIndex 1))).mem_range_of_π₀_eq hpath).1
      ((mem_range_fdVectIncl_one_iff K _).2 (hfin _))
    have := (mem_range_fdVectIncl_one_iff K _).1 hrange
    rw [← TensorFamily.segalMap_preimage_one]
    exact this
  exact isWeakEquivalence_of_isIso _

end Vect

end CobordismLurie.DualPartRecWitnesses
