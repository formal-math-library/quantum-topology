import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.DerivationArrows
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.InfinityCat.ConstantDiagramInitial
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Identity arrows of square-zero triangles

Among the pairs with an arrow from a triangle to their square-zero triangle the identity arrows
are final over pairs.  The one of an algebra with the zero module is also initial over the
source: maps out of a constant triangle are maps out of its first value, and maps out of the zero
module are maps of algebras.

## Main definitions and results

* `DerivedGeometry.Cotangent.identityArrows`.
* `DerivedGeometry.Cotangent.isFinalOver_identityArrows`,
  `DerivedGeometry.Cotangent.isInitialOver_identityArrows`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

noncomputable section

namespace DerivedGeometry.Cotangent

open InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable (k : Type u) [CommRing k]

/-- A pair with the identity of its square-zero triangle. -/
def identityArrows : animatedModules k ⟶ triangleArrows k :=
  pullback.lift (𝟙 _) (squareZeroTriangle k ≫ constantArrows _)
    (by rw [Category.id_comp, Category.assoc, constantArrows_arrowTarget, Category.comp_id])

theorem identityArrows_fst : identityArrows k ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

theorem identityArrows_base : identityArrows k ≫ arrowsBase k = squareZeroTriangle k := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  rw [Category.assoc, constantArrows_arrowSource, Category.comp_id]

/-- The first vertex of a square-zero triangle is the algebra. -/
theorem squareZeroTriangle_evalAt_zero :
    squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k :=
  (squareZeroTriangle_vertex k 0).trans (toAlgebra_ι k).symm

variable {k} {T : SSet.{u + 1}}

/-- The homotopy of a family of arrows at a vertex at which it is an identity arrow is constant. -/
theorem lift_const_uncurry_arrows (σ : T ⟶ triangleArrows k) (v : T _⦋0⦌)
    (m : (animatedModules k) _⦋0⦌) (hv : σ.app _ v = (identityArrows k).app _ m) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const v) ≫ uncurry (σ ≫ pullback.snd _ _) =
      SSet.const ((squareZeroTriangle k).app _ m) := by
  have e : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const v) =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ SSet.const v := by
    rw [lift_whiskerLeft, SSet.comp_const]
  have h : (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ T) ≫ σ ≫ pullback.snd _ _ =
      ((SSet.const m : (Δ[0] : SSet.{u + 1}) ⟶ animatedModules k) ≫ squareZeroTriangle k) ≫
        constantArrows _ := by
    rw [← Category.assoc, SSet.const_comp, hv, ← SSet.const_comp m, Category.assoc,
      identityArrows, pullback.lift_snd, Category.assoc]
  rw [e, Category.assoc, ← uncurry_natural_left, h, constantArrows,
    ← curry_natural_left, uncurry_curry, whiskerLeft_snd, lift_snd_assoc, SSet.const_comp,
    SSet.comp_const]

/-- **Identity arrows are final over pairs.** -/
theorem isFinalOver_identityArrows (m : (animatedModules k) _⦋0⦌) :
    IsFinalOver (pullback.fst (squareZeroTriangle k) (arrowTarget _))
      ((identityArrows k).app _ m) := by
  intro n σ τ hστ hσ
  have := CatTransfer.innerFibration_from
    ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))
  have hq : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) :=
    ⟨fun _ _ _ _ _ => ⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  obtain ⟨l, hl, hl₁, -⟩ := exists_lift_homotopy_one
    (p := SSet.stdSimplex.isTerminalObj₀.from _) (∂Δ[n + 1] : SSet.Subcomplex.{u + 1} _)
    (fun b => by rw [SSet.boundary_obj_eq_univ 0 (n + 1)]; trivial)
    (uncurry (σ ≫ pullback.snd _ _)) (τ ≫ squareZeroTriangle k)
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (by
      refine (InfinityCat.comp_evalAt _ _).symm.trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (σ ≫ ·) pullback.condition.symm).trans ?_
      rw [reassoc_of% hστ])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun j b _ hb => by
      have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      let v : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ (Fin.last _)).op b,
          by rw [SSet.boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
      have hv : v = boundaryVertex n (Fin.last (n + 1)) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last i))))
      have h := lift_const_uncurry_arrows σ v m ((congrArg (σ.app _) hv).trans hσ)
      exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq
        ((SSet.Edge.id_edge _).trans ((congrArg SSet.yonedaEquiv h).trans
          (SSet.yonedaEquiv_const_one _)).symm)⟩)
  refine ⟨pullback.lift (f := squareZeroTriangle k) (g := arrowTarget _) τ (curry l)
    (by exact ((InfinityCat.comp_evalAt (curry l) _).trans (by rw [uncurry_curry]; exact hl₁)).symm),
    pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans hστ.symm).symm.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [← curry_natural_left, hl, curry_uncurry]

/-- **The identity arrow of a zero module is initial over the source.** -/
theorem isInitialOver_identityArrows (A : (animatedAlgebras k) _⦋0⦌) :
    IsInitialOver (arrowsBase k)
      ((identityArrows k).app _ ((zeroSection k).app _ A)) := by
  intro n σ τ hστ hσ
  let P := algebraPresheaves k
  let Tri := (ihom (Δ[2] : SSet.{u + 1})).obj P
  let ev : Tri ⟶ P := SSet.evalAt P (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))
  let D : (Δ[n + 1] : SSet.{u + 1}).Subcomplex := ∂Δ[n + 1]
  have hD : ∀ b : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => by
    simp [D, SSet.boundary_obj_eq_univ]
  let m := σ ≫ pullback.fst _ _
  let H : (Δ[1] : SSet.{u + 1}) ⊗ (D : SSet.{u + 1}) ⟶ Tri := uncurry (σ ≫ pullback.snd _ _)
  have hH : ∀ i : Fin 2, HomInitial.endMap i (D : SSet.{u + 1}) ≫ H =
      (σ ≫ pullback.snd _ _) ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) :=
    fun i => (InfinityCat.comp_evalAt _ _).symm
  have hH₀ : HomInitial.endMap 0 (D : SSet.{u + 1}) ≫ H = D.ι ≫ τ := by
    rw [hH, Category.assoc]
    exact hστ
  have hH₁ : HomInitial.endMap 1 (D : SSet.{u + 1}) ≫ H = m ≫ squareZeroTriangle k := by
    rw [hH, Category.assoc]
    exact (congrArg (σ ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm
  have hfirst : ∀ {j : ℕ} (b : (Δ[n + 1] : SSet.{u + 1}) _⦋j⦌), b ∉ D.obj (op ⦋j⦌) →
      (⟨_, hD ((Δ[n + 1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op b)⟩ :
        (D : SSet.{u + 1}) _⦋0⦌) = boundaryVertex n 0 := fun b hb => by
    have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
      by_contra h
      exact hb h
    obtain ⟨i, hi⟩ := hs 0
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ =>
      le_antisymm (((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _))
  -- the algebras
  have := CatTransfer.innerFibration_from P
  have hq : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) :=
    ⟨fun _ _ _ _ _ => ⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  obtain ⟨l, hl, hl₀, -⟩ := exists_lift_homotopy_zero (p := SSet.stdSimplex.isTerminalObj₀.from P)
    D hD (H ≫ ev) (τ ≫ ev) (SSet.stdSimplex.isTerminalObj₀.from _)
    (by rw [← Category.assoc]; exact congrArg (· ≫ ev) hH₀)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun j b _ hb => by
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (show _ = SSet.const (ev.app _ ((squareZeroTriangle k).app _
          ((zeroSection k).app _ A))) from ?_)).mpr ?_
      · rw [← Category.assoc]
        refine (congrArg (· ≫ ev) (lift_const_uncurry_arrows σ _ ((zeroSection k).app _ A)
          ((congrArg (σ.app _) (hfirst b hb)).trans hσ))).trans ?_
        exact SSet.const_comp _ _
      · rw [SSet.yonedaEquiv_const_one]
        exact isCoCartesianEdge_σ inferInstance _)
  have hyD : D.ι ≫ HomInitial.endMap 1 _ ≫ l =
      m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k := by
    rw [← squareZeroTriangle_evalAt_zero, show D.ι ≫ HomInitial.endMap 1 _ ≫ l =
      HomInitial.endMap 1 (D : SSet.{u + 1}) ≫ Δ[1] ◁ D.ι ≫ l from rfl, hl,
      reassoc_of% hH₁]
  let y : (Δ[n + 1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    SSet.Subcomplex.lift (HomInitial.endMap 1 _ ≫ l) (InfinityCat.range_le_fullSubcomplex _
      fun v => by
        rw [show (HomInitial.endMap 1 _ ≫ l).app _ v = _ from
          congrArg (fun φ => φ.app _ (⟨v, hD v⟩ : (D : SSet.{u + 1}) _⦋0⦌)) hyD]
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
          ((m ≫ animatedModules.toAlgebra k).app _ _).2)
  have hy : y ≫ animatedAlgebras.ι k = HomInitial.endMap 1 _ ≫ l := SSet.Subcomplex.lift_ι _ _
  -- the pairs
  obtain ⟨M, hM, hMy⟩ := IsInitialOver.exists_extension (π := animatedModules.toAlgebra k) D hD m y
    (by
      rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
      exact (Category.assoc _ _ _).trans (hyD.symm.trans ((congrArg (D.ι ≫ ·) hy.symm).trans
        (Category.assoc _ _ _).symm)))
    (fun j b _ hb => by
      convert isInitialOver_zeroSection A using 1
      refine (congrArg (m.app _) (hfirst b hb)).trans ?_
      refine (congrArg ((pullback.fst _ _ : triangleArrows k ⟶ _).app _) hσ).trans ?_
      exact congrArg (fun φ => φ.app _ ((zeroSection k).app _ A)) (identityArrows_fst k))
  -- the arrows
  let swap : ∀ Z : SSet.{u + 1}, Z ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Z :=
    fun Z => lift (snd _ _) (fst _ _)
  obtain ⟨F, hFD, hF₀, hF₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := ev) D (swap _ ≫ H)
    (g₀ := τ) (g₁ := M ≫ squareZeroTriangle k)
    (by rw [← hH₀, ← Category.assoc]; rfl)
    (by rw [reassoc_of% hM, ← hH₁, ← Category.assoc]; rfl)
    (swap _ ≫ l)
    (by rw [Category.assoc, ← hl]; rfl)
    (by rw [← hl₀, ← Category.assoc]; rfl)
    (by
      rw [Category.assoc, squareZeroTriangle_evalAt_zero, reassoc_of% hMy, hy, ← Category.assoc]
      rfl)
    (fun j b hb => by
      refine (congrArg (IsInitialOver ev) ?_).mpr (isInitialOver_evalAt_zero (E := P) 2
        (z := (squareZeroTriangle k).app _ ((zeroSection k).app _ A))
        ((animatedAlgebras.ι k).app _ A) ?_)
      · let v : (D : SSet.{u + 1}) _⦋0⦌ :=
          ⟨(Δ[n + 1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op b, hD _⟩
        refine (congrArg (fun φ : (D : SSet.{u + 1}) ⟶ Tri => φ.app _ v) hστ).symm.trans ?_
        refine (congrArg ((arrowsBase k).app _)
          ((congrArg (σ.app _) (hfirst b hb)).trans hσ)).trans ?_
        exact congrArg (fun φ => φ.app _ ((zeroSection k).app _ A)) (identityArrows_base k)
      · rw [← NatTrans.comp_app_apply, zeroSection_squareZeroTriangle,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_natural_left, uncurry_curry,
          whiskerLeft_snd, lift_snd_assoc, SSet.const_comp])
  refine ⟨pullback.lift (f := squareZeroTriangle k) (g := arrowTarget _) M (curry (lift (snd _ _) (fst _ _) ≫ F))
    (by exact ((InfinityCat.comp_evalAt _ _).trans (by
      rw [uncurry_curry, ← hF₁, ← Category.assoc]; rfl)).symm), pullback.hom_ext ?_ ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans hM)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [← curry_natural_left,
      show (Δ[1] : SSet.{u + 1}) ◁ D.ι ≫ lift (snd _ _) (fst _ _) ≫ F =
        lift (snd _ _) (fst _ _) ≫ D.ι ▷ Δ[1] ≫ F from rfl, hFD]
    exact curry_uncurry _
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    refine (InfinityCat.comp_evalAt _ _).trans ?_
    rw [uncurry_curry, ← hF₀, ← Category.assoc]
    rfl

end DerivedGeometry.Cotangent
