import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Positive
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Realize
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Pairings over a point in the same component

Two pairings with the same positive object lie in one component of the space of pairings over it
when an isomorphism of their objects over `⟨2⟩`, fixing the positive one, carries the arrow of
the first to that of the second: by completeness the isomorphism is a path of objects over the
positive one, the arrow moves along it, and two arrows with the same ends and the same class are
joined by a path over their ends.

## Main results

* `CobordismLow.DimensionOne.exists_path_over`: isomorphisms over a point are paths over it.
* `CobordismLow.DimensionOne.π₀_mk_eq_of_iso`: the criterion.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

/-- Two points of a fibre of a Kan fibration in one component of the homotopy fibre are joined
by a path in the fibre. -/
theorem exists_path_of_π₀_eq {E B : SSet.{0}} {p : E ⟶ B} [Fibration p] {v : Δ[0] ⟶ B}
    {a b : E _⦋0⦌} (ha : (SSet.const a : Δ[0] ⟶ E) ≫ p = 𝟙 _ ≫ v)
    (hb : (SSet.const b : Δ[0] ⟶ E) ≫ p = 𝟙 _ ≫ v)
    (h : SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift (f := p) (g := v) ha)) =
      SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift (f := p) (g := v) hb))) :
    ∃ γ : Δ[1] ⟶ E, intervalVertex 0 ≫ γ = SSet.const a ∧ intervalVertex 1 ≫ γ = SSet.const b ∧
      γ ≫ p = SSet.stdSimplex.isTerminalObj₀.from _ ≫ v := by
  have sq := IsPullback.of_hasPullback p v
  have : Fibration (pullback.snd p v) := fibration_of_isPullback sq
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (pullback p v) :=
    (isFibrant_iff_of_isTerminal (pullback.snd p v) SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  have key : ∀ (c : E _⦋0⦌) (hc : (SSet.const c : Δ[0] ⟶ E) ≫ p = 𝟙 _ ≫ v),
      SSet.mapπ₀ (hoPullback.lift sq.w)
          (SSet.π₀.mk (SSet.yonedaEquiv (pullback.lift (SSet.const c) (𝟙 _) hc))) =
        SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift (f := p) (g := v) hc)) := fun c hc => by
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hoPullback.comp_lift]
    exact congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t))
      (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  obtain ⟨E'⟩ := nonempty_edge_of_π₀_mk_eq _
    ((isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.1
      ((key a ha).trans (h.trans (key b hb).symm)))
  refine ⟨SSet.yonedaEquiv.symm E'.edge ≫ pullback.fst p v, ?_, ?_, ?_⟩
  · rw [← Category.assoc, intervalVertex_zero_comp_edge, ← eq_const_yonedaEquiv,
      pullback.lift_fst]
  · rw [← Category.assoc, intervalVertex_one_comp_edge, ← eq_const_yonedaEquiv,
      pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd p v)
        (SSet.stdSimplex.isTerminalObj₀.from _)]

/-- Every morphism between objects over `⟨0⟩` of a symmetric monoidal Segal space is
invertible. -/
theorem isIso_hoCat_zero {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (hA : IsSymmetricMonoidal A) {a b : hoCat (A.obj (0 : ℕ))} (u : a ⟶ b) :
    IsIso u := by
  have := hA.isEquivalence_hoSegalFunctor 0
  have hsub : ∀ {a b : hoCat (A.obj (0 : ℕ))} (u v : a ⟶ b), u = v := fun u v =>
    (hoSegalFunctor A 0).map_injective (funext fun β => β.elim0)
  obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 a
  obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 b
  obtain ⟨v⟩ := hA.nonempty_hoCat_zero_hom (hoCat.mk b) (hoCat.mk a)
  exact ⟨v, hsub _ _, hsub _ _⟩

variable {G : Diagram}

/-- The levels of an injectively fibrant diagram, in the slice at zero, are Kan complexes. -/
theorem kanComplex_zeroSlice_levelsOf (hG : Canon.IsInjectivelyFibrant G) (m : SegalGamma)
    (n : ℕ) : SSet.KanComplex (((levelsOf G).obj m).zeroSlice _⦋n⦌) :=
  hG.kanComplex_obj _

/-- A map carries the point of an object to that of its image. -/
theorem app_objZero {X Y : NUpleSimplicialSpace.{0} 1} (f : X ⟶ Y) (x : X.Obj) :
    ((Bridge.zeroSliceMap f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) =
      Y.objZero (objMap f x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) x

/-- The two Segal maps on objects over two labels form a weak equivalence to the product. -/
theorem isWeakEquivalence_lift_segal (hA : IsSymmetricMonoidal (levelsOf G)) :
    IsWeakEquivalence (lift
      ((Bridge.zeroSliceMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌))
      ((Bridge.zeroSliceMap ((levelsOf G).map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌))) := by
  let q (β : Fin 2) : ((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌ ⟶
      ((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    (Bridge.zeroSliceMap ((levelsOf G).map (SegalGamma.segalMorphism 2 β))).app (op ⦋0⦌)
  let Z := fun _ : Fin 2 => ((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋0⦌
  let i : (∏ᶜ Z) ≅ ((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋0⦌ ⊗
      ((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    { hom := lift (Pi.π Z 0) (Pi.π Z 1)
      inv := Pi.lift (Fin.cases (fst _ _) fun _ => snd _ _)
      hom_inv_id := Pi.hom_ext _ _ (Fin.forall_fin_two.2
        ⟨by simp; rfl, by simp; rfl⟩)
      inv_hom_id := by
        ext : 1 <;> simp
        rfl }
  have h : Pi.lift q ≫ i.hom = lift (q 0) (q 1) := by
    refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_) <;> exact Pi.lift_π _ _
  exact h ▸ IsWeakEquivalence.comp (hA.2 2 _)
    (@isWeakEquivalence_of_isIso _ _ i.hom i.isIso_hom)

/-- On the fibre of the first object over a point, the second object is a weak equivalence. -/
theorem isWeakEquivalence_fibre_segal (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidal (levelsOf G))
    (x₀ : Δ[0] ⟶ ((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋0⦌) :
    IsWeakEquivalence (pullback.fst
        ((Bridge.zeroSliceMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌)) x₀ ≫
      (Bridge.zeroSliceMap ((levelsOf G).map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌)) := by
  let A := levelsOf G
  let f (β : Fin 2) : A.obj (2 : ℕ) ⟶ A.obj (1 : ℕ) := A.map (SegalGamma.segalMorphism 2 β)
  let q (β : Fin 2) : (A.obj (2 : ℕ)).zeroSlice _⦋0⦌ ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    (Bridge.zeroSliceMap (f β)).app (op ⦋0⦌)
  have : SSet.KanComplex ((A.obj (2 : ℕ)).zeroSlice _⦋0⦌) := kanComplex_zeroSlice_levelsOf hG _ 0
  have : SSet.KanComplex ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) := kanComplex_zeroSlice_levelsOf hG _ 0
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have : Fibration (q 0) := fibration_map_labelLevel_segalMorphism hG 0
  have hψ : IsWeakEquivalence (lift (q 0) (q 1)) := isWeakEquivalence_lift_segal hA
  have sqF := IsPullback.of_hasPullback (q 0) x₀
  have : Fibration (pullback.snd (q 0) x₀) := fibration_of_isPullback sqF
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (pullback (q 0) x₀) :=
    (isFibrant_iff_of_isTerminal (pullback.snd (q 0) x₀)
      SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  have : Fibration (fst ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)) :=
    fibration_fst _ _
  have sqY : IsPullback (lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ x₀) (𝟙 _))
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (fst ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)) x₀ :=
    .of_isLimit' ⟨lift_fst _ _⟩ (PullbackCone.IsLimit.mk (lift_fst _ _)
      (fun s => s.fst ≫ snd _ _)
      (fun s => CartesianMonoidalCategory.hom_ext _ _
        (by
          rw [Category.assoc, lift_fst, s.condition, ← Category.assoc]
          exact congrArg (· ≫ x₀) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
        (by rw [Category.assoc, lift_snd, Category.comp_id]))
      (fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun s m hm _ => by rw [← hm, Category.assoc, lift_snd, Category.comp_id]))
  change IsWeakEquivalence (pullback.fst (q 0) x₀ ≫ q 1)
  exact isWeakEquivalence_of_isPullback_of_isPullback hψ (lift_fst _ _) sqY sqF
      (ψ := pullback.fst (q 0) x₀ ≫ q 1)
      (CartesianMonoidalCategory.hom_ext _ _
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x₀)
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).trans (pullback.condition.symm.trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm)))
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).trans
          ((Category.comp_id _).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm)))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An isomorphism over `⟨2⟩` fixing the first object is the morphism of a path of objects over
that object. -/
theorem exists_path_over (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G))
    [SSet.KanComplex (((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋1⦌)]
    [SSet.KanComplex (((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌ ⊗
      ((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌)]
    {t t' : ((levelsOf G).obj (2 : ℕ)).Obj} {c : ((levelsOf G).obj (1 : ℕ)).Obj}
    (e : objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0)) t = c)
    (e' : objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0)) t' = c)
    (Φ : hoCat.mk t ⟶ hoCat.mk t') [IsIso Φ]
    (hΦ : (hoCat.map ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).map Φ =
      eqToHom (congrArg hoCat.mk (e.trans e'.symm))) :
    ∃ (h : Δ[1] ⟶ ((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ h = SSet.const (((levelsOf G).obj (2 : ℕ)).objZero t))
      (h₁ : intervalVertex 1 ≫ h = SSet.const (((levelsOf G).obj (2 : ℕ)).objZero t')),
      h ≫ (Bridge.zeroSliceMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) =
          SSet.const (((levelsOf G).obj (1 : ℕ)).objZero c) ∧
        pathHom h h₀ h₁ = Φ := by
  let A := levelsOf G
  let f (β : Fin 2) : A.obj (2 : ℕ) ⟶ A.obj (1 : ℕ) := A.map (SegalGamma.segalMorphism 2 β)
  let q (β : Fin 2) : (A.obj (2 : ℕ)).zeroSlice _⦋0⦌ ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    (Bridge.zeroSliceMap (f β)).app (op ⦋0⦌)
  have : ∀ n, SSet.KanComplex ((A.obj (1 : ℕ)).zeroSlice _⦋n⦌) :=
    kanComplex_zeroSlice_levelsOf hG _
  have := this 0
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
    ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌ ⊗ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have : Fibration (q 0) := fibration_map_labelLevel_segalMorphism hG 0
  -- the fibre over the positive object
  let x₀ : Δ[0] ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ := SSet.const ((A.obj (1 : ℕ)).objZero c)
  have sqF := IsPullback.of_hasPullback (q 0) x₀
  have : Fibration (pullback.snd (q 0) x₀) := fibration_of_isPullback sqF
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (pullback (q 0) x₀) :=
    (isFibrant_iff_of_isTerminal (pullback.snd (q 0) x₀)
      SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  have hF : IsWeakEquivalence (pullback.fst (q 0) x₀ ≫ q 1) :=
    isWeakEquivalence_fibre_segal hG hA.1 x₀
  have hw : ∀ s, objMap (f 0) s = c →
      (SSet.const ((A.obj (2 : ℕ)).objZero s) : Δ[0] ⟶ _) ≫ q 0 = 𝟙 _ ≫ x₀ := fun s hs => by
    rw [SSet.const_comp, Category.id_comp, app_objZero, hs]
  let z (s) (hs : objMap (f 0) s = c) : (pullback (q 0) x₀) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const ((A.obj (2 : ℕ)).objZero s)) (𝟙 _) (hw s hs))
  have hz : ∀ s hs, (pullback.fst (q 0) x₀).app (op ⦋0⦌) (z s hs) =
      (A.obj (2 : ℕ)).objZero s := fun s hs => by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hz₁ : ∀ s hs, (pullback.fst (q 0) x₀ ≫ q 1).app (op ⦋0⦌) (z s hs) =
      (A.obj (1 : ℕ)).objZero (objMap (f 1) s) := fun s hs =>
    (congrArg ((q 1).app (op ⦋0⦌)) (hz s hs)).trans (app_objZero (f 1) s)
  let φ : hoCat.mk (objMap (f 1) t) ⟶ hoCat.mk (objMap (f 1) t') := (hoCat.map (f 1)).map Φ
  have : IsIso φ := Functor.map_isIso (hoCat.map (f 1)) Φ
  obtain ⟨η, η₀, η₁, m₀, m₁, hη⟩ := exists_pathHom_lift
    (isCompleteSegalSpace_zeroSlice (hA.2 (1 : ℕ))) hF (hz₁ t e) (hz₁ t' e')
    φ
  have h₀ : intervalVertex 0 ≫ η ≫ pullback.fst (q 0) x₀ =
      SSet.const ((A.obj (2 : ℕ)).objZero t) := by
    rw [← Category.assoc, η₀, SSet.const_comp, hz _ e]
  have h₁ : intervalVertex 1 ≫ η ≫ pullback.fst (q 0) x₀ =
      SSet.const ((A.obj (2 : ℕ)).objZero t') := by
    rw [← Category.assoc, η₁, SSet.const_comp, hz _ e']
  have hc : (η ≫ pullback.fst (q 0) x₀) ≫ q 0 = SSet.const ((A.obj (1 : ℕ)).objZero c) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  refine ⟨η ≫ pullback.fst (q 0) x₀, h₀, h₁, hc, ?_⟩
  have := Bridge.isEquivalence_segalPair hA.1
  refine (Functor.prod' (hoCat.map (f 0)) (hoCat.map (f 1))).map_injective (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ hΦ.symm
    have hh : ∀ (s s' : (A.obj (1 : ℕ)).Obj) (r : Δ[1] ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
        (r₀ : intervalVertex 0 ≫ r = SSet.const ((A.obj (1 : ℕ)).objZero s))
        (r₁ : intervalVertex 1 ≫ r = SSet.const ((A.obj (1 : ℕ)).objZero s')) (hs : s = c)
        (hs' : s' = c), r = SSet.const ((A.obj (1 : ℕ)).objZero c) →
        pathHom r r₀ r₁ = eqToHom (congrArg hoCat.mk (hs.trans hs'.symm)) := by
      intro s s' r r₀ r₁ hs hs' hr
      subst hs hs' hr
      exact (pathHom_const _).trans (eqToHom_refl _ _).symm
    exact (map_pathHom (f 0) _ h₀ h₁ (by rw [← Category.assoc, h₀, SSet.const_comp, app_objZero])
      (by rw [← Category.assoc, h₁, SSet.const_comp, app_objZero])).trans
      (hh _ _ _ _ _ e e' hc)
  · refine Eq.trans ?_ hη
    refine (map_pathHom (f 1) _ h₀ h₁ (by rw [← Category.assoc, h₀, SSet.const_comp, app_objZero])
      (by rw [← Category.assoc, h₁, SSet.const_comp, app_objZero])).trans ?_
    congr 1

/-- Two points of a fibre lie in one component when two consecutive paths over the base point
join them. -/
theorem π₀_mk_eq_of_paths_over {E B : SSet.{0}} {f : E ⟶ B} {x : Δ[0] ⟶ B}
    {p q : (pullback f x) _⦋0⦌} (T₁ T₂ : Δ[1] ⟶ E)
    (h₁ : T₁ ≫ f = SSet.stdSimplex.isTerminalObj₀.from _ ≫ x)
    (h₂ : T₂ ≫ f = SSet.stdSimplex.isTerminalObj₀.from _ ≫ x)
    (c₁ : intervalVertex 0 ≫ T₁ = SSet.const ((pullback.fst f x).app _ p))
    (c₁₂ : intervalVertex 1 ≫ T₁ = intervalVertex 0 ≫ T₂)
    (c₂ : intervalVertex 1 ≫ T₂ = SSet.const ((pullback.fst f x).app _ q)) :
    SSet.π₀.mk p = SSet.π₀.mk q := by
  let S₁ := pullback.lift (f := f) (g := x) T₁ _ h₁
  let S₂ := pullback.lift (f := f) (g := x) T₂ _ h₂
  have ext : ∀ (r : (pullback f x) _⦋0⦌) (s : Δ[0] ⟶ pullback f x),
      s ≫ pullback.fst f x = SSet.const ((pullback.fst f x).app _ r) →
        SSet.yonedaEquiv s = r := fun r s hs => by
    refine SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans
      (pullback.hom_ext (hs.trans ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply])
  rw [← ext p (intervalVertex 0 ≫ S₁) (by rw [Category.assoc, pullback.lift_fst, c₁]),
    ← ext q (intervalVertex 1 ≫ S₂) (by rw [Category.assoc, pullback.lift_fst, c₂])]
  have e : intervalVertex 1 ≫ S₁ = intervalVertex 0 ≫ S₂ :=
    pullback.hom_ext (by simp only [S₁, S₂, Category.assoc, pullback.lift_fst, c₁₂])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (π₀_mk_intervalVertex_comp S₁ 0 1).trans ((congrArg
    (fun s => SSet.π₀.mk (SSet.yonedaEquiv s)) e).trans (π₀_mk_intervalVertex_comp S₂ 0 1))

/-- Two arrows whose classes form a square with the morphisms of paths of their ends are joined
by a path of arrows over those paths followed by one with constant ends. -/
theorem exists_edge_paths {X : NUpleSimplicialSpace.{0} 1}
    [SSet.KanComplex (X.zeroSlice _⦋1⦌)] [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
    [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)]
    [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))]
    [Fibration (lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))]
    (hX : IsSegalSpace X.zeroSlice) {x x' y y' : X.Obj} (f u : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hf₀ : intervalVertex 0 ≫ f = SSet.const (X.objZero x))
    (hf₁ : intervalVertex 1 ≫ f = SSet.const (X.objZero x'))
    (hu₀ : intervalVertex 0 ≫ u = SSet.const (X.objZero y))
    (hu₁ : intervalVertex 1 ≫ u = SSet.const (X.objZero y'))
    [IsIso (pathHom f hf₀ hf₁)] {a a' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource X.zeroSlice a = X.objZero x) (ht : edgeTarget X.zeroSlice a = X.objZero y)
    (hs' : edgeSource X.zeroSlice a' = X.objZero x')
    (ht' : edgeTarget X.zeroSlice a' = X.objZero y')
    (w : pathHom f hf₀ hf₁ ≫ hoCat.homOfEdge a' hs' ht' =
      hoCat.homOfEdge a hs ht ≫ pathHom u hu₀ hu₁) :
    ∃ σ γ : Δ[1] ⟶ X.zeroSlice _⦋1⦌,
      σ ≫ lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) = lift f u ∧
        γ ≫ lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
            SSet.stdSimplex.isTerminalObj₀.from _ ≫
              lift (SSet.const (X.objZero x')) (SSet.const (X.objZero y')) ∧
        intervalVertex 0 ≫ σ = SSet.const a ∧
        intervalVertex 1 ≫ σ = intervalVertex 0 ≫ γ ∧
        intervalVertex 1 ≫ γ = SSet.const a' := by
  let ends := lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  obtain ⟨H, hH, hH₀⟩ := exists_lift_homotopy ends 0 (SSet.const a : Δ[0] ⟶ _)
    (snd Δ[0] Δ[1] ≫ lift f u) (by
      rw [lift_snd_assoc, comp_lift, SSet.const_comp]
      change _ = lift (intervalVertex 0 ≫ f) (intervalVertex 0 ≫ u)
      rw [hf₀, hu₀, ← hs, ← ht]
      ext : 1 <;> simp [SSet.const_comp])
  let σ : Δ[1] ⟶ X.zeroSlice _⦋1⦌ :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H
  have hσ : σ ≫ ends = lift f u := by
    rw [Category.assoc, hH, lift_snd_assoc, Category.id_comp]
  have hσ₀ : intervalVertex 0 ≫ σ = SSet.const a := by
    refine Eq.trans ?_ hH₀
    rw [← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp; rfl))
  let b : (X.zeroSlice _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv (intervalVertex 1 ≫ σ)
  have hσ₁ : intervalVertex 1 ≫ σ = SSet.const b := eq_const_yonedaEquiv _
  have constInj : ∀ {v v' : (X.zeroSlice _⦋0⦌) _⦋0⦌},
      (SSet.const v : Δ[0] ⟶ _) = SSet.const v' → v = v' := fun hv =>
    (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv hv).trans (SSet.yonedaEquiv_const _))
  have es := congrArg (· ≫ fst _ _) hσ
  have et := congrArg (· ≫ snd _ _) hσ
  simp only [ends, Category.assoc, lift_fst, lift_snd] at es et
  have hbs : edgeSource X.zeroSlice b = X.objZero x' :=
    constInj ((SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ _) hσ₁.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) es).trans hf₁))))
  have hbt : edgeTarget X.zeroSlice b = X.objZero y' :=
    constInj ((SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ _) hσ₁.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) et).trans hu₁))))
  have square := homOfEdge_comp_pathHom hX σ hσ₀ hσ₁ hs ht hbs hbt f u es.symm et.symm
    hf₀ hf₁ hu₀ hu₁
  have hcls : hoCat.homOfEdge b hbs hbt = hoCat.homOfEdge a' hs' ht' :=
    (cancel_epi (pathHom f hf₀ hf₁)).1 (square.symm.trans w.symm)
  rw [← classHom_mk_point b hbs hbt, ← classHom_mk_point a' hs' ht'] at hcls
  -- two arrows with the same ends and the same class
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := exists_path_of_π₀_eq (p := ends) _ _
    ((classHom_bijective hX _ _).1 hcls)
  exact ⟨σ, γ, hσ, hγ, hσ₀, hσ₁.trans hγ₀.symm, hγ₁⟩

/-- The positive object of a pairing over a point is the object of that point. -/
theorem objMap_pairingPoints_pullback {x : (Δ[0] : SSet.{0}) ⟶ mapSpace (corep (Index.mk 1 0)) G}
    (r : (pullback (Canon.mapSpace.precomp (corepMap (pointArrow 0) ≫ dualBase.points) G) x)
      _⦋0⦌) :
    objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0))
        (pairingPoints ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ r)) =
      (Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app _ (SSet.yonedaEquiv x) := by
  let pos := corepMap (pointArrow 0) ≫ dualBase.points
  let P := pullback.fst (Canon.mapSpace.precomp pos G) x
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := Canon.mapSpace.precomp pos G) (g := x)) (op ⦋0⦌)) r
  have h₂ : (Canon.mapSpace.precomp pos G).app _ (P.app _ r) = SSet.yonedaEquiv x :=
    h₁.trans (congrArg (x.app _) (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
  refine Eq.trans ?_ (congrArg ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app _) h₂)
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (precomp_positivePoint_evalCorep G) _) (P.app _ r)).symm

/-- A path of pairings whose positive objects are constant at the object of a point lies over
that point. -/
theorem comp_precomp_positive_eq {x : (Δ[0] : SSet.{0}) ⟶ mapSpace (corep (Index.mk 1 0)) G}
    {T : Δ[1] ⟶ mapSpace dualBase G} {l : Δ[1] ⟶ G.obj (objectsIndex 2)}
    {r : Δ[1] ⟶ G.obj (objectsIndex 0)} (ho : T ≫ objectsMap G = lift l r)
    (hl : l ≫ G.map (labelLevel (SegalGamma.segalMorphism 2 0)) =
      SSet.const (((levelsOf G).obj (1 : ℕ)).objZero
        ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app _ (SSet.yonedaEquiv x)))) :
    T ≫ Canon.mapSpace.precomp (corepMap (pointArrow 0) ≫ dualBase.points) G =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ x := by
  let pos := corepMap (pointArrow 0) ≫ dualBase.points
  have hpos : Canon.mapSpace.precomp pos G ≫ (evalIso G (objectsLevel 1)).hom =
      (objectsMap G ≫ fst _ _) ≫ G.map (labelLevel (SegalGamma.segalMorphism 2 0)) := by
    rw [Canon.mapSpace.precomp_comp, Category.assoc]
    simp only [objectsMap, Category.assoc]
    exact congrArg (_ ≫ ·) (precomp_evalIso _ _ _ _ (objectsLevel_comp_labelLevel _))
  have hc : x ≫ (evalIso G (objectsLevel 1)).hom = SSet.const (((levelsOf G).obj (1 : ℕ)).objZero
      ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app _ (SSet.yonedaEquiv x))) :=
    (congrArg (· ≫ _) (eq_const_yonedaEquiv x)).trans (SSet.const_comp _ _)
  refine (cancel_mono (evalIso G (objectsLevel 1)).hom).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (T ≫ ·) hpos)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hc).trans (SSet.comp_const _ _))).symm
  exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ho).trans (lift_fst _ _)))))).trans hl

/-- Paths of the objects and of the unit of two pairings, along which the classes of their
arrows agree, lift to two consecutive paths of pairings, the second with constant ends. -/
theorem exists_pairing_paths (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G))
    [SSet.KanComplex (((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋1⦌)]
    [SSet.KanComplex (((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌ ⊗
      ((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌)]
    [SSet.KanComplex (((levelsOf G).obj (0 : ℕ)).zeroSlice _⦋1⦌)]
    [SSet.KanComplex (((levelsOf G).obj (0 : ℕ)).zeroSlice _⦋0⦌ ⊗
      ((levelsOf G).obj (0 : ℕ)).zeroSlice _⦋0⦌)]
    {p q : (mapSpace dualBase G) _⦋0⦌}
    {h : Δ[1] ⟶ ((levelsOf G).obj (2 : ℕ)).zeroSlice _⦋0⦌}
    (hh₀ : intervalVertex 0 ≫ h =
      SSet.const (((levelsOf G).obj (2 : ℕ)).objZero (pairingPoints p)))
    (hh₁ : intervalVertex 1 ≫ h =
      SSet.const (((levelsOf G).obj (2 : ℕ)).objZero (pairingPoints q)))
    [IsIso (pathHom h hh₀ hh₁)]
    {z : Δ[1] ⟶ ((levelsOf G).obj (0 : ℕ)).zeroSlice _⦋0⦌}
    (hz₀ : intervalVertex 0 ≫ z =
      SSet.const (((levelsOf G).obj (0 : ℕ)).objZero (pairingUnit p)))
    (hz₁ : intervalVertex 1 ≫ z =
      SSet.const (((levelsOf G).obj (0 : ℕ)).objZero (pairingUnit q)))
    (w : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map
          (pathHom h hh₀ hh₁) ≫ pairingHom q =
        pairingHom p ≫ (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).map
          (pathHom z hz₀ hz₁)) :
    ∃ T₁ T₂ : Δ[1] ⟶ mapSpace dualBase G, T₁ ≫ objectsMap G = lift h z ∧
      T₂ ≫ objectsMap G =
        lift (SSet.const (((levelsOf G).obj (2 : ℕ)).objZero (pairingPoints q)))
          (SSet.const (((levelsOf G).obj (0 : ℕ)).objZero (pairingUnit q))) ∧
      intervalVertex 0 ≫ T₁ = SSet.const p ∧ intervalVertex 1 ≫ T₁ = intervalVertex 0 ≫ T₂ ∧
      intervalVertex 1 ≫ T₂ = SSet.const q := by
  let A := levelsOf G
  let T := pairingPoints p
  let T' := pairingPoints q
  let U := pairingUnit p
  let U' := pairingUnit q
  have k : ∀ n, SSet.KanComplex ((A.obj (1 : ℕ)).zeroSlice _⦋n⦌) :=
    kanComplex_zeroSlice_levelsOf hG _
  have := k 0
  have := k 1
  have := k 2
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
    ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌ ⊗ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  let fold := A.map (SegalGamma.ofFun (m' := 1) ![1, 1])
  let unit := A.map (SegalGamma.ofFun (m' := 1) ![])
  let f₀ : (A.obj (2 : ℕ)).zeroSlice _⦋0⦌ ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    (Bridge.zeroSliceMap fold).app (op ⦋0⦌)
  let u₀ : (A.obj (0 : ℕ)).zeroSlice _⦋0⦌ ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    (Bridge.zeroSliceMap unit).app (op ⦋0⦌)
  let a : ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ := levelEdge (pairingArrow p)
  let a' : ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ := levelEdge (pairingArrow q)
  have hs : edgeSource (A.obj (1 : ℕ)).zeroSlice a = (A.obj (1 : ℕ)).objZero (objMap fold T) :=
    (vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_one_pairingArrow p))
  have ht : edgeTarget (A.obj (1 : ℕ)).zeroSlice a = (A.obj (1 : ℕ)).objZero (objMap unit U) :=
    (vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_zero_pairingArrow p))
  have hs' : edgeSource (A.obj (1 : ℕ)).zeroSlice a' = (A.obj (1 : ℕ)).objZero (objMap fold T') :=
    (vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_one_pairingArrow q))
  have ht' : edgeTarget (A.obj (1 : ℕ)).zeroSlice a' = (A.obj (1 : ℕ)).objZero (objMap unit U') :=
    (vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_zero_pairingArrow q))
  let ends : (A.obj (1 : ℕ)).zeroSlice _⦋1⦌ ⟶
      (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ ⊗ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌ :=
    lift ((A.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((A.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  have : Fibration ends := fibration_edgeEnds hG
  have hf₀ : intervalVertex 0 ≫ h ≫ f₀ = SSet.const ((A.obj (1 : ℕ)).objZero (objMap fold T)) := by
    rw [← Category.assoc, hh₀, SSet.const_comp, app_objZero]
  have hf₁ : intervalVertex 1 ≫ h ≫ f₀ =
      SSet.const ((A.obj (1 : ℕ)).objZero (objMap fold T')) := by
    rw [← Category.assoc, hh₁, SSet.const_comp, app_objZero]
  have hu₀ : intervalVertex 0 ≫ z ≫ u₀ = SSet.const ((A.obj (1 : ℕ)).objZero (objMap unit U)) := by
    rw [← Category.assoc, hz₀, SSet.const_comp, app_objZero]
  have hu₁ : intervalVertex 1 ≫ z ≫ u₀ =
      SSet.const ((A.obj (1 : ℕ)).objZero (objMap unit U')) := by
    rw [← Category.assoc, hz₁, SSet.const_comp, app_objZero]
  have : IsIso (pathHom (h ≫ f₀) hf₀ hf₁) := by
    rw [← map_pathHom fold h hh₀ hh₁ hf₀ hf₁]
    exact Functor.map_isIso _ _
  obtain ⟨σ, γ, hσ, hγ, hσ₀, hσγ, hγ₁⟩ := exists_edge_paths
    (isCompleteSegalSpace_zeroSlice (hA.2 (1 : ℕ))).1 (h ≫ f₀) (z ≫ u₀) hf₀ hf₁ hu₀ hu₁
    hs ht hs' ht' (by
      rw [← map_pathHom fold h hh₀ hh₁ hf₀ hf₁, ← map_pathHom unit z hz₀ hz₁ hu₀ hu₁]
      exact w)
  -- the two paths of pairings
  have pb := isPullback_pairingSquare G
  have pv : ∀ r : (mapSpace dualBase G) _⦋0⦌, (SSet.const r : Δ[0] ⟶ _) ≫ objectsMap G =
      lift (SSet.const ((A.obj (2 : ℕ)).objZero (pairingPoints r)))
        (SSet.const ((A.obj (0 : ℕ)).objZero (pairingUnit r))) := fun r => by
    ext : 1 <;> simp [objectsMap, SSet.const_comp] <;> rfl
  have pa : ∀ r : (mapSpace dualBase G) _⦋0⦌, (SSet.const r : Δ[0] ⟶ _) ≫ arrowsMap G =
      SSet.const (levelEdge (pairingArrow r)) := fun r => SSet.const_comp r (arrowsMap G)
  let T₁ : Δ[1] ⟶ mapSpace dualBase G := pb.lift σ (lift h z)
    (hσ.trans (lift_map _ _ _ _).symm)
  let T₂ : Δ[1] ⟶ mapSpace dualBase G := pb.lift γ
    (lift (SSet.const ((A.obj (2 : ℕ)).objZero T')) (SSet.const ((A.obj (0 : ℕ)).objZero U'))) (by
      refine hγ.trans (Eq.trans ?_ (lift_map _ _ _ _).symm)
      rw [comp_lift, SSet.comp_const, SSet.comp_const]
      refine Eq.trans ?_ (congrArg₂ lift (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm)
      exact congrArg₂ lift (congrArg SSet.const (app_objZero fold T').symm)
        (congrArg SSet.const (app_objZero unit U').symm))
  have a₁ : T₁ ≫ arrowsMap G = σ := pb.lift_fst _ _ _
  have o₁ : T₁ ≫ objectsMap G = lift h z := pb.lift_snd _ _ _
  have a₂ : T₂ ≫ arrowsMap G = γ := pb.lift_fst _ _ _
  have o₂ : T₂ ≫ objectsMap G = lift (SSet.const ((A.obj (2 : ℕ)).objZero T'))
      (SSet.const ((A.obj (0 : ℕ)).objZero U')) := pb.lift_snd _ _ _
  refine ⟨T₁, T₂, o₁, o₂, pb.hom_ext ?_ ?_, pb.hom_ext ?_ ?_, pb.hom_ext ?_ ?_⟩
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a₁).trans hσ₀)).trans (pa p).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) o₁).trans ((comp_lift _ _ _).trans
      (congrArg₂ lift hh₀ hz₀)))).trans (pv p).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a₁).trans hσγ)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) a₂)).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) o₁).trans ((comp_lift _ _ _).trans
      (congrArg₂ lift hh₁ hz₁)))).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) o₂).trans
        ((comp_lift _ _ _).trans
          (congrArg₂ lift (SSet.comp_const _ _) (SSet.comp_const _ _))))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a₂).trans hγ₁)).trans (pa q).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) o₂).trans ((comp_lift _ _ _).trans
      (congrArg₂ lift (SSet.comp_const _ _) (SSet.comp_const _ _))))).trans (pv q).symm

/-- Two pairings over a point of the positive objects lie in one component of the pairings over
it when an isomorphism of their objects that fixes the positive one commutes with their
arrows. -/
theorem π₀_mk_eq_of_iso (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G))
    {x : (Δ[0] : SSet.{0}) ⟶ mapSpace (corep (Index.mk 1 0)) G}
    {p q : (pullback (Canon.mapSpace.precomp (corepMap (pointArrow 0) ≫ dualBase.points) G) x)
      _⦋0⦌}
    (Φ : hoCat.mk (X := (levelsOf G).obj (2 : ℕ))
        (pairingPoints ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ p)) ≅
      hoCat.mk (X := (levelsOf G).obj (2 : ℕ))
        (pairingPoints ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ q)))
    {h₀ : (hoCat.map ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).obj (hoCat.mk _) = _}
    (hΦ : (hoCat.map ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).map Φ.hom = eqToHom h₀)
    (ζ : hoCat.mk (X := (levelsOf G).obj (0 : ℕ))
        (pairingUnit ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ p)) ⟶
      hoCat.mk (X := (levelsOf G).obj (0 : ℕ))
        (pairingUnit ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ q)))
    (w : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ.hom ≫
        pairingHom ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ q) =
      pairingHom ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ p) ≫
        (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).map ζ) :
    SSet.π₀.mk p = SSet.π₀.mk q := by
  let A := levelsOf G
  let P := pullback.fst (Canon.mapSpace.precomp (corepMap (pointArrow 0) ≫ dualBase.points) G) x
  have k : ∀ (m : SegalGamma) n, SSet.KanComplex ((A.obj m).zeroSlice _⦋n⦌) :=
    kanComplex_zeroSlice_levelsOf hG
  have := k (2 : ℕ) 1
  have := k (2 : ℕ) 2
  have := k (2 : ℕ) 0
  have := k (0 : ℕ) 1
  have := k (0 : ℕ) 2
  have := k (0 : ℕ) 0
  have := kanComplex_tensor ((A.obj (2 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (2 : ℕ)).zeroSlice _⦋0⦌)
  have := kanComplex_tensor ((A.obj (0 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (0 : ℕ)).zeroSlice _⦋0⦌)
  have := kanComplex_tensor ((A.obj (0 : ℕ)).zeroSlice _⦋0⦌)
    ((A.obj (0 : ℕ)).zeroSlice _⦋0⦌ ⊗ (A.obj (0 : ℕ)).zeroSlice _⦋0⦌)
  obtain ⟨h, hh₀, hh₁, hhc, hhΦ⟩ := exists_path_over hG hA (objMap_pairingPoints_pullback p)
    (objMap_pairingPoints_pullback q) Φ.hom hΦ
  have := isIso_hoCat_zero hA.1 ζ
  obtain ⟨z, hz₀, hz₁, hzζ⟩ :=
    exists_pathHom_eq (isCompleteSegalSpace_zeroSlice (hA.2 (0 : ℕ))) ζ
  have : IsIso (pathHom h hh₀ hh₁) := by rw [hhΦ]; infer_instance
  obtain ⟨T₁, T₂, o₁, o₂, h₁, h₁₂, h₂⟩ := exists_pairing_paths hG hA (p := P.app _ p)
    (q := P.app _ q) hh₀ hh₁ hz₀ hz₁ (by rw [hhΦ, hzζ]; exact w)
  refine π₀_mk_eq_of_paths_over T₁ T₂ (comp_precomp_positive_eq o₁ hhc)
    (comp_precomp_positive_eq o₂ ?_) h₁ h₁₂ h₂
  exact (SSet.const_comp _ _).trans
    (congrArg SSet.const ((app_objZero (A.map (SegalGamma.segalMorphism 2 0)) _).trans
      (congrArg (A.obj (1 : ℕ)).objZero (objMap_pairingPoints_pullback q))))

end CobordismLow.DimensionOne
