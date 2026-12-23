import Canon.AlgebraicTopology.LoopSpace.IteratedRecognition

universe u

open CategoryTheory Limits CategoryTheory.SimplicialObject

namespace Operad

/-- Degenerate: `𝒟₀(2) = 𝒞(2) × 𝒞₀(2)` is empty, since two little `0`-cubes always overlap. -/
theorem isEmpty_prodLittleCubes_zero_two (C : Operad.{0}) :
    IsEmpty ((C.prodLittleCubes 0).ops 2) := by
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨-, c, hc⟩ := (c : C.ops 2 × (littleCubes 0).ops 2)
  have h := hc (show (0 : Fin 2) ≠ 1 by decide)
  have hx : ∀ r, (Fin.elim0 : Fin 0 → ℝ) ∈ (c r).openBox := fun _ ↦
    Set.mem_univ_pi.2 fun i ↦ i.elim0
  exact Set.disjoint_left.1 h (hx 0) (hx 1)

/-- Characterisation: `𝒟ₙ = 𝒞 × 𝒞ₙ` is `Σ`-free when `𝒞` is. -/
theorem isSigmaFree_prodLittleCubes (C : Operad.{0}) (hC : C.IsSigmaFree) (n : ℕ) :
    (C.prodLittleCubes n).IsSigmaFree :=
  fun j σ _ h ↦ hC j σ _ (congrArg Prod.fst h)

end Operad

namespace PointedTopCat

/-- Degenerate: `F̃(0)`, the based self-maps of `S⁰`, has exactly two elements (`f ↦ f(true)`). -/
theorem nonempty_sphereSelfMap_zero_equiv_bool : Nonempty (SphereSelfMap.{u} 0 ≃ Bool) :=
  ⟨(sphereZeroHomEquiv sphereZero.{u}).trans Equiv.ulift⟩

/-- The constant self-map of `S⁰`. -/
def sphereZeroConst : SphereSelfMap.{u} 0 := (sphereZeroHomEquiv sphereZero).symm ⟨false⟩

/-- Path components of based spaces. -/
def pi0 : PointedTopCat.{u} ⥤ Type u where
  obj X := ZerothHomotopy X.right
  map f := TypeCat.ofHom (Quotient.map' f.right.hom fun _ _ h ↦ h.map f.right.hom.continuous)
  map_id X := by ext x; induction x using Quotient.inductionOn'; rfl
  map_comp f g := by ext x; induction x using Quotient.inductionOn'; rfl

/-- Path components of based spaces, on the based homotopy category. -/
def pi0Homotopy : HomotopyCat.{u} ⥤ Type u :=
  CategoryTheory.Quotient.lift homotopic pi0 fun _ _ _ _ h ↦ by
    obtain ⟨H⟩ := h
    ext x
    induction x using Quotient.inductionOn' with | h x => ?_
    exact Quotient.sound ⟨Path.mk ⟨fun t ↦ H (t, x),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩ (H.apply_zero x) (H.apply_one x)⟩

/-- Non-instance: the constant map `S⁰ → S⁰` (degree `0`) is not in `F(0)`. -/
theorem sphereZeroConst_not_mem_homotopyEquivs :
    sphereZeroConst.{u} ∉ SphereSelfMap.homotopyEquivs.{u} 0 := by
  intro h
  have h1 : IsIso ((Quotient.functor homotopic.{u}).map
      (sphereZeroConst.{u} : sphere.{u} 0 ⟶ sphere 0)) :=
    (isUnit_iff_isIso _).1 ((IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 h))
  have h2 : IsIso (pi0.map (sphereZeroConst.{u} : sphere.{u} 0 ⟶ sphere 0)) :=
    Functor.map_isIso pi0Homotopy
      ((Quotient.functor homotopic.{u}).map (sphereZeroConst.{u} : sphere.{u} 0 ⟶ sphere 0))
  have hinj := ((isIso_iff_bijective _).1 h2).1
  have hj : (⟦⟨false⟩⟧ : ZerothHomotopy (ULift.{u} Bool)) = ⟦⟨true⟩⟧ :=
    hinj (a₁ := (⟦⟨false⟩⟧ : ZerothHomotopy (ULift.{u} Bool))) (a₂ := ⟦⟨true⟩⟧) (by rfl)
  obtain ⟨γ⟩ := Quotient.exact hj
  have h01 : γ 0 = γ 1 := PreconnectedSpace.constant inferInstance γ.continuous
  rw [γ.source, γ.target] at h01
  exact absurd (congrArg ULift.down h01) (by decide)

/-- The constant self-map of `Sⁿ`, at the basepoint. -/
def sphereConst (n : ℕ) : SphereSelfMap.{u} n :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ (sphere.{u} n).pt)) rfl

/-- Degenerate: `S` sends the constant self-map of `Sⁿ` to that of `Sⁿ⁺¹` (the suspension is
reduced: `{∗} × I` is collapsed). -/
theorem suspend_sphereConst (n : ℕ) :
    SphereSelfMap.suspend n (sphereConst.{u} n) = sphereConst (n + 1) := by
  refine Under.UnderMorphism.ext ?_
  ext q
  induction q using Quot.ind with | mk p => ?_
  exact Quot.sound ⟨.inl rfl, .inr (.inl rfl)⟩

open scoped unitInterval in
/-- The reduced suspension preserves based homotopy: `Σf ≃ Σg` when `f ≃ g`. -/
theorem suspension_homotopic {X Y : PointedTopCat.{u}} {f g : X ⟶ Y} (h : homotopic f g) :
    homotopic (suspension.map f) (suspension.map g) := by
  obtain ⟨K⟩ := h
  have hK : ∀ t, K (t, X.pt) = Y.pt := fun t ↦ K.prop' t rfl
  let r := fun p q : Y.right × I ↦ SuspensionCollapsed Y.pt p ∧ SuspensionCollapsed Y.pt q
  have hc : ∀ t (p : X.right × I), SuspensionCollapsed X.pt p →
      SuspensionCollapsed Y.pt (K (t, p.1), p.2) :=
    fun t p hp ↦ hp.imp (fun e ↦ by simp only at e ⊢; rw [e, hK]) id
  let G : I × (suspension.obj X).right → (suspension.obj Y).right := fun p ↦
    Quot.map (fun q : X.right × I ↦ (K (p.1, q.1), q.2)) (fun _ _ hpq ↦ ⟨hc _ _ hpq.1,
      hc _ _ hpq.2⟩) p.2
  have hG : Continuous G := by
    refine Topology.IsQuotientMap.continuous_lift_prod_right
      (f := Quot.mk (fun p q : X.right × I ↦
        SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q)) isQuotientMap_quot_mk ?_
    exact continuous_quot_mk.comp ((K.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  refine ⟨⟨⟨⟨G, hG⟩, ?_, ?_⟩, ?_⟩⟩
  · intro q; induction q using Quot.ind with | mk p => ?_
    exact congrArg (fun y ↦ Quot.mk r (y, p.2)) (K.apply_zero p.1)
  · intro q; induction q using Quot.ind with | mk p => ?_
    exact congrArg (fun y ↦ Quot.mk r (y, p.2)) (K.apply_one p.1)
  · intro t q hq
    rw [Set.mem_singleton_iff.1 hq]
    exact Quot.sound ⟨.inl (hK t), .inr (.inl rfl)⟩

/-- Characterisation: `S` maps `SF(n)` into `SF(n + 1)` (`Σ` of a map homotopic to the identity
is homotopic to the identity). -/
theorem suspend_mem_homotopicToId {n : ℕ} {f : SphereSelfMap.{u} n}
    (hf : f ∈ SphereSelfMap.homotopicToId n) :
    SphereSelfMap.suspend n f ∈ SphereSelfMap.homotopicToId (n + 1) := by
  let F : HomotopyCat.{u} ⥤ HomotopyCat.{u} := CategoryTheory.Quotient.lift homotopic
    (suspension ⋙ Quotient.functor homotopic) fun _ _ _ _ h ↦
      CategoryTheory.Quotient.sound _ (suspension_homotopic h)
  have h1 : (Quotient.functor homotopic.{u}).map (show sphere n ⟶ sphere n from f) = 𝟙 _ :=
    Submonoid.mem_bot.1 (Submonoid.mem_comap.1 hf)
  refine Submonoid.mem_comap.2 (Submonoid.mem_bot.2 ?_)
  change F.map ((Quotient.functor homotopic.{u}).map (show sphere n ⟶ sphere n from f)) = 𝟙 _
  rw [h1]
  exact F.map_id _

/-- Test (`n = 0`): `c₀(x, const) = x ∘ const` is the basepoint. -/
theorem op_sphereZeroConst_smul (X : PointedTopCat.{u}) (x : ((iteratedLoop 0).obj X).right) :
    MulOpposite.op sphereZeroConst.{u} • x = X.pt :=
  rfl

/-- Test (`n = 0`): `c₀(x, f) = x ∘ f` is `x` if `f(true) = true` and the basepoint
otherwise. -/
theorem op_sphereSelfMap_zero_smul (X : PointedTopCat.{u}) (f : SphereSelfMap.{u} 0)
    (x : ((iteratedLoop 0).obj X).right) :
    MulOpposite.op f • x = if (sphereZeroHomEquiv _ f).down then x else X.pt :=
  rfl

/-- Characterisation: under `ΩⁿX ≅ T(Sⁿ, X)`, `cₙ(x, f) = x ∘ f` (precomposition, a right
action). -/
theorem iteratedLoopHomEquiv_smul (n : ℕ) (X : PointedTopCat.{u}) (f : SphereSelfMap.{u} n)
    (x : ((iteratedLoop n).obj X).right) :
    iteratedLoopHomEquiv n X (MulOpposite.op f • x) =
      (show sphere n ⟶ sphere n from f) ≫ iteratedLoopHomEquiv n X x :=
  Equiv.apply_symm_apply _ _

end PointedTopCat

namespace Operad

variable {C : Operad.{u}}

/-- Degenerate: `|D_*𝒞(0)|` is a single point, as `Q𝒞(0)` must be. -/
theorem LevelwiseRealization.subsingleton_zero (Q : C.LevelwiseRealization) :
    Subsingleton (geometricRealization.obj (cechNerveTerminalFromFunctor.obj
      (TopCat.of (C.ops 0)))) :=
  (Q.equiv 0).symm.injective.subsingleton

/-- Characterisation: the `Σⱼ`-action of `Q𝒞` is determined by (c): any two realizations agree. -/
theorem LevelwiseRealization.relabel_transport (Q Q' : C.LevelwiseRealization) {m n : ℕ}
    (e : Fin m ≃ Fin n) (c : Q.op.ops m) :
    (Q'.equiv n).symm (Q.equiv n (Q.op.relabel e c)) =
      Q'.op.relabel e ((Q'.equiv m).symm (Q.equiv m c)) := by
  apply (Q'.equiv n).injective
  rw [Homeomorph.apply_symm_apply, Q'.equiv_relabel, Homeomorph.apply_symm_apply, Q.equiv_relabel]

/-- Characterisation: the unit of `Q𝒞` is determined by (b): any two realizations agree. -/
theorem LevelwiseRealization.one_transport (Q Q' : C.LevelwiseRealization)
    (z : geometricRealization.obj (cechNerveTerminalFromFunctor.obj (TopCat.of PUnit.{u + 1}))) :
    (Q'.equiv 1).symm (Q.equiv 1 Q.op.one) = Q'.op.one := by
  apply (Q'.equiv 1).injective
  rw [Homeomorph.apply_symm_apply, Q'.equiv_one z, Q.equiv_one z]

end Operad
