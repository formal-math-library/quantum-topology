import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ProductArrows

/-!
# Pinned simplices from pinned vertices

A point of a level of the pinned space is a point of the level of the given space together with
pinned points over its vertices.  Hence, if the vertices of a simplex are those of a face and one
more, the square formed by forgetting pins and by taking that face and that vertex is a strict
pullback along a Kan fibration, so a homotopy pullback at every level of the second direction.

## Main results

* `HigherCat.Bridge.pinned_hom_ext`, `HigherCat.Bridge.exists_pinned_lift`
* `HigherCat.Bridge.isPullback_pinned_face_vertex`
* `HigherCat.Bridge.isHomotopyPullback_pinned_face_vertex`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The map taking a vertex of the simplices of a level. -/
abbrev vertexApp (Y : SimplicialObject (SimplicialObject SSet.{u})) (a b : SimplexCategoryᵒᵖ)
    (v : Fin (a.unop.len + 1)) : (Y.obj a).obj b ⟶ (Y _⦋0⦌).obj b :=
  (Y.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app b

/-- Forgetting pins commutes with taking a vertex. -/
theorem pinnedι_vertexApp (a b : SimplexCategoryᵒᵖ) (v : Fin (a.unop.len + 1)) :
    vertexApp (pinned Y) a b v ≫ ((pinnedι Y).app (op ⦋0⦌)).app b =
      ((pinnedι Y).app a).app b ≫ vertexApp Y a b v :=
  congrArg (fun t => t.app b) ((pinnedι Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op)

variable {T : SSet.{u}} {a b : SimplexCategoryᵒᵖ}

/-- The marks of the vertices of a pinned simplex. -/
noncomputable abbrev marksApp (a b : SimplexCategoryᵒᵖ) :
    ((pinned Y).obj a).obj b ⟶ (vertexPower.obj a).obj ((discreteSpace (levelPoint Y 0)).obj b) :=
  hoPullback.snd (((vertexLeg Y).app a).app b) (((markLeg Y).app a).app b)

/-- The paths to the marks of the vertices of a pinned simplex. -/
noncomputable abbrev pinsApp (a b : SimplexCategoryᵒᵖ) :
    ((pinned Y).obj a).obj b ⟶ pathSpace ((vertexPower.obj a).obj ((Y _⦋0⦌).obj b)) :=
  hoPullback.path (((vertexLeg Y).app a).app b) (((markLeg Y).app a).app b)

/-- Maps into a level of the pinned space are given by their three components. -/
theorem pinned_hom_ext_components {φ ψ : T ⟶ ((pinned Y).obj a).obj b}
    (h₁ : φ ≫ ((pinnedι Y).app a).app b = ψ ≫ ((pinnedι Y).app a).app b)
    (h₂ : φ ≫ marksApp a b = ψ ≫ marksApp a b) (h₃ : φ ≫ pinsApp a b = ψ ≫ pinsApp a b) : φ = ψ :=
  hoPullback.hom_ext h₁ h₂ h₃

/-- The pins start at the vertices. -/
@[reassoc]
theorem pinsApp_ev_zero : pinsApp a b ≫ pathSpace.ev _ 0 =
    ((pinnedι Y).app a).app b ≫ ((vertexLeg Y).app a).app b :=
  (hoPullback.condition₀ _ _).symm

/-- The pins end at the marks. -/
@[reassoc]
theorem pinsApp_ev_one : pinsApp a b ≫ pathSpace.ev _ 1 =
    marksApp a b ≫ ((markLeg Y).app a).app b :=
  (hoPullback.condition₁ _ _).symm

/-- The mark of a vertex of a pinned simplex. -/
@[reassoc]
theorem vertexApp_marksApp (v : Fin (a.unop.len + 1)) :
    vertexApp (pinned Y) a b v ≫ marksApp (op ⦋0⦌) b ≫
        vertexPower.π (op ⦋0⦌) ((discreteSpace (levelPoint Y 0)).obj b) (0 : Fin 1) =
      marksApp a b ≫ vertexPower.π a _ v :=
  hoPullback.map_snd_assoc _ _ _ (congrArg (fun t => t.app b)
      ((vertexLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm)
    (congrArg (fun t => t.app b)
      ((markLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm) _

/-- The pin of a vertex of a pinned simplex. -/
@[reassoc]
theorem vertexApp_pinsApp (v : Fin (a.unop.len + 1)) :
    vertexApp (pinned Y) a b v ≫ pinsApp (op ⦋0⦌) b ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌).obj b) (0 : Fin 1)) =
      pinsApp a b ≫ (ihom Δ[1]).map (vertexPower.π a _ v) :=
  (hoPullback.map_path_assoc _ _ _ (congrArg (fun t => t.app b)
      ((vertexLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm)
    (congrArg (fun t => t.app b)
      ((markLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm) _).trans
    (congrArg (pinsApp a b ≫ ·) ((ihom Δ[1]).map_comp _ _).symm)

/-- Paths of families agree when their paths at every vertex agree. -/
theorem pathSpace_power_hom_ext {K B : SSet.{u}} {φ ψ : K ⟶ pathSpace ((vertexPower.obj a).obj B)}
    (h : ∀ v, φ ≫ (ihom Δ[1]).map (vertexPower.π a B v) =
      ψ ≫ (ihom Δ[1]).map (vertexPower.π a B v)) : φ = ψ := by
  have e := congrArg (· ≫ vertexPower.toPathSpace a B)
    (vertexPower.hom_ext (φ := φ ≫ vertexPower.ofPathSpace a B)
      (ψ := ψ ≫ vertexPower.ofPathSpace a B) h)
  simpa only [Category.assoc, vertexPower.ofPathSpace_toPathSpace, Category.comp_id] using e

/-- Maps into a level of the pinned space agree when their images and their pinned vertices
agree. -/
theorem pinned_hom_ext {φ ψ : T ⟶ ((pinned Y).obj a).obj b}
    (h : φ ≫ ((pinnedι Y).app a).app b = ψ ≫ ((pinnedι Y).app a).app b)
    (hv : ∀ v, φ ≫ vertexApp (pinned Y) a b v = ψ ≫ vertexApp (pinned Y) a b v) : φ = ψ := by
  refine pinned_hom_ext_components h (vertexPower.hom_ext fun v => ?_)
    (pathSpace_power_hom_ext fun v => ?_)
  · rw [Category.assoc, Category.assoc, ← vertexApp_marksApp, ← Category.assoc, hv v,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, ← vertexApp_pinsApp, ← Category.assoc, hv v,
      Category.assoc]

/-- A map into a level of the given space and pins of its vertices give a map into the level of
the pinned space. -/
theorem exists_pinned_lift (f : T ⟶ (Y.obj a).obj b)
    (g : Fin (a.unop.len + 1) → (T ⟶ ((pinned Y) _⦋0⦌).obj b))
    (h : ∀ v, g v ≫ ((pinnedι Y).app (op ⦋0⦌)).app b = f ≫ vertexApp Y a b v) :
    ∃ φ : T ⟶ ((pinned Y).obj a).obj b, φ ≫ ((pinnedι Y).app a).app b = f ∧
      ∀ v, φ ≫ vertexApp (pinned Y) a b v = g v := by
  let B := (Y _⦋0⦌).obj b
  let D := (discreteSpace (levelPoint Y 0)).obj b
  let m : T ⟶ (vertexPower.obj a).obj D :=
    vertexPower.lift a fun v => g v ≫ marksApp (op ⦋0⦌) b ≫ vertexPower.π (op ⦋0⦌) D (0 : Fin 1)
  let p : T ⟶ pathSpace ((vertexPower.obj a).obj B) :=
    (vertexPower.lift a fun v => g v ≫ pinsApp (op ⦋0⦌) b ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) B (0 : Fin 1))) ≫ vertexPower.toPathSpace a B
  have hp : ∀ v, p ≫ (ihom Δ[1]).map (vertexPower.π a B v) = g v ≫ pinsApp (op ⦋0⦌) b ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) B (0 : Fin 1)) := fun v =>
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.toPathSpace_map_π B v)).trans (vertexPower.lift_π _ v))
  have hleg : ((vertexLeg Y).app (op ⦋0⦌)).app b ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1) = 𝟙 B := by
    change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  have hev : ∀ v i, p ≫ pathSpace.ev _ i ≫ vertexPower.π a B v =
      g v ≫ pinsApp (op ⦋0⦌) b ≫ pathSpace.ev _ i ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1) :=
    fun v i => by
      rw [← pathSpace.map_ev, ← Category.assoc, hp v, Category.assoc, Category.assoc,
        pathSpace.map_ev]
  have h₀ : f ≫ ((vertexLeg Y).app a).app b = p ≫ pathSpace.ev _ 0 := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc p, hev]
    exact (h v).symm.trans (congrArg (g v ≫ ·) ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) hleg.symm).trans (pinsApp_ev_zero_assoc _).symm)))
  have h₁ : m ≫ ((markLeg Y).app a).app b = p ≫ pathSpace.ev _ 1 := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc p, hev]
    refine Eq.trans ?_ (congrArg (g v ≫ ·) (pinsApp_ev_one_assoc _).symm)
    change (g v ≫ marksApp (op ⦋0⦌) b ≫ vertexPower.π (op ⦋0⦌) D (0 : Fin 1)) ≫
      (pointsMap (Y _⦋0⦌)).app b = g v ≫ marksApp (op ⦋0⦌) b ≫
        ((vertexPower.obj (op ⦋0⦌)).map ((pointsMap (Y _⦋0⦌)).app b)) ≫ _
    rw [vertexPower.map_π, Category.assoc, Category.assoc]
  let φ : T ⟶ ((pinned Y).obj a).obj b := hoPullback.mk f m p h₀ h₁
  have φ₁ : φ ≫ marksApp a b = m := hoPullback.mk_snd _ _ _ _ _
  have φ₂ : φ ≫ pinsApp a b = p := hoPullback.mk_path _ _ _ _ _
  refine ⟨φ, hoPullback.mk_fst _ _ _ _ _, fun v => pinned_hom_ext_components ?_
    (vertexPower.hom_ext fun w => ?_) (pathSpace_power_hom_ext fun w => ?_)⟩
  · rw [Category.assoc, pinnedι_vertexApp, ← Category.assoc, h v]
    exact congrArg (· ≫ vertexApp Y a b v) (hoPullback.mk_fst _ _ _ _ _)
  · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc, vertexApp_marksApp, ← Category.assoc, φ₁]
    exact vertexPower.lift_π _ v
  · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc, vertexApp_pinsApp, ← Category.assoc, φ₂, hp,
      Category.assoc]

section Face

variable (a b) {a' : SimplexCategoryᵒᵖ} (θ : a'.unop ⟶ a.unop) (v : Fin (a.unop.len + 1))

/-- The map taking a face and a vertex of the simplices of a level. -/
abbrev faceVertexApp (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    (Y.obj a).obj b ⟶ (Y.obj a').obj b ⊗ (Y _⦋0⦌).obj b :=
  CartesianMonoidalCategory.lift ((Y.map θ.op).app b) (vertexApp Y a b v)

/-- A vertex of a face is a vertex of the simplex. -/
theorem face_vertexApp (W : SimplicialObject (SimplicialObject SSet.{u}))
    (w : Fin (a'.unop.len + 1)) :
    (W.map θ.op).app b ≫ vertexApp W a' b w = vertexApp W a b (θ.toOrderHom w) := by
  rw [← NatTrans.comp_app, ← W.map_comp]
  exact congrArg (fun t => (W.map t).app b) ((op_comp).symm.trans
    (congrArg Quiver.Hom.op (SimplexCategory.const_comp _ _ _)))

variable {a b θ v}

/-- If the vertices are those of a face and one more, a pinned simplex is a simplex with that
pinned face and that pinned vertex. -/
theorem isPullback_pinned_face_vertex (hθ : Function.Injective θ.toOrderHom)
    (hv : ∀ w, θ.toOrderHom w ≠ v) (hcov : ∀ w, w = v ∨ ∃ w', θ.toOrderHom w' = w) :
    IsPullback (faceVertexApp a b θ v (pinned Y)) (((pinnedι Y).app a).app b)
      (((pinnedι Y).app a').app b ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app b)
      (faceVertexApp a b θ v Y) := by
  have w : faceVertexApp a b θ v (pinned Y) ≫
      (((pinnedι Y).app a').app b ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app b) =
      ((pinnedι Y).app a).app b ≫ faceVertexApp a b θ v Y := by
    rw [lift_map, comp_lift]
    congr 1
    · exact congrArg (fun t => t.app b) ((pinnedι Y).naturality θ.op)
    · exact pinnedι_vertexApp a b v
  have hsplit : ∀ (s : PullbackCone (((pinnedι Y).app a').app b ⊗ₘ
      ((pinnedι Y).app (op ⦋0⦌)).app b) (faceVertexApp a b θ v Y)),
      (s.fst ≫ fst _ _) ≫ ((pinnedι Y).app a').app b = s.snd ≫ (Y.map θ.op).app b ∧
        (s.fst ≫ snd _ _) ≫ ((pinnedι Y).app (op ⦋0⦌)).app b = s.snd ≫ vertexApp Y a b v := by
    intro s
    have h₁ := congrArg (· ≫ fst _ _) s.condition
    have h₂ := congrArg (· ≫ snd _ _) s.condition
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd] at h₁ h₂
    exact ⟨(Category.assoc _ _ _).trans h₁, (Category.assoc _ _ _).trans h₂⟩
  have hlift : ∀ s : PullbackCone (((pinnedι Y).app a').app b ⊗ₘ
      ((pinnedι Y).app (op ⦋0⦌)).app b) (faceVertexApp a b θ v Y),
      ∃ φ : s.pt ⟶ ((pinned Y).obj a).obj b, φ ≫ faceVertexApp a b θ v (pinned Y) = s.fst ∧
        φ ≫ ((pinnedι Y).app a).app b = s.snd := by
    intro s
    obtain ⟨h₁, h₂⟩ := hsplit s
    classical
    let g : Fin (a.unop.len + 1) → (s.pt ⟶ ((pinned Y) _⦋0⦌).obj b) := fun u =>
      if h : u = v then s.fst ≫ snd _ _
      else (s.fst ≫ fst _ _) ≫ vertexApp (pinned Y) a' b ((hcov u).resolve_left h).choose
    obtain ⟨φ, hφ, hφv⟩ := exists_pinned_lift s.snd g fun u => by
      by_cases h : u = v
      · subst h
        simp only [g, dite_true]
        exact h₂
      · simp only [g, dif_neg h]
        rw [Category.assoc, pinnedι_vertexApp, ← Category.assoc, h₁, Category.assoc,
          face_vertexApp, ((hcov u).resolve_left h).choose_spec]
    refine ⟨φ, ?_, hφ⟩
    rw [comp_lift]
    ext : 1
    · rw [lift_fst]
      refine pinned_hom_ext ?_ fun u => ?_
      · rw [h₁, ← hφ, Category.assoc, Category.assoc]
        exact congrArg (φ ≫ ·) (congrArg (fun t => t.app b) ((pinnedι Y).naturality θ.op))
      · rw [Category.assoc, face_vertexApp, hφv]
        simp only [g, dif_neg (hv u)]
        congr 1
        exact congrArg (vertexApp (pinned Y) a' b)
          (hθ ((hcov _).resolve_left (hv u)).choose_spec)
    · rw [lift_snd, hφv]
      simp only [g, dite_true]
  choose φ hφ₁ hφ₂ using hlift
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ φ hφ₁ hφ₂ fun s m hm₁ hm₂ => ?_⟩⟩
  refine pinned_hom_ext (hm₂.trans (hφ₂ s).symm) fun u => ?_
  have e := hm₁.trans (hφ₁ s).symm
  rcases hcov u with rfl | ⟨u', rfl⟩
  · simpa using congrArg (· ≫ snd _ _) e
  · have := congrArg (· ≫ fst _ _ ≫ vertexApp (pinned Y) a' b u') e
    simpa [face_vertexApp] using this

/-- If the vertices are those of a face and one more, forgetting pins and taking the face and the
vertex form a homotopy pullback at every level of the second direction. -/
theorem isHomotopyPullback_pinned_face_vertex (hrows : ∀ c, IsSegalSpace (Y.obj c))
    (hθ : Function.Injective θ.toOrderHom) (hv : ∀ w, θ.toOrderHom w ≠ v)
    (hcov : ∀ w, w = v ∨ ∃ w', θ.toOrderHom w' = w) :
    IsHomotopyPullback (((pinnedι Y).app a).app b) (faceVertexApp a b θ v (pinned Y))
      (faceVertexApp a b θ v Y)
      (((pinnedι Y).app a').app b ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app b) := by
  have hD : SSet.KanComplex ((discreteSpace (levelPoint Y 0)).obj b) :=
    discrete_kanComplex (levelPoint Y 0)
  have hY : ∀ c, SSet.KanComplex ((Y.obj c).obj b) := fun c => (hrows c).kanComplex_obj b
  have hP : ∀ c, SSet.KanComplex (((pinned Y).obj c).obj b) := fun c =>
    (isSegalSpace_pinned_row hrows c).kanComplex_obj b
  have hF : ∀ c, Fibration (((pinnedι Y).app c).app b) := fun c => by
    have := kanComplex_vertexPower c ((discreteSpace (levelPoint Y 0)).obj b)
    have := hY (op ⦋0⦌)
    have := kanComplex_vertexPower c ((Y _⦋0⦌).obj b)
    exact @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app c).app b)
      (((markLeg Y).app c).app b) (kanComplex_vertexPower c _) this
  have := fibration_tensorHom (((pinnedι Y).app a').app b) (((pinnedι Y).app (op ⦋0⦌)).app b)
  have := kanComplex_tensor ((Y.obj a').obj b) ((Y _⦋0⦌).obj b)
  have := kanComplex_tensor (((pinned Y).obj a').obj b) (((pinned Y) _⦋0⦌).obj b)
  exact .of_isWeakEquivalence_lift (isPullback_pinned_face_vertex hθ hv hcov).w.symm
    (isWeakEquivalence_hoPullback_lift_of_isPullback (isPullback_pinned_face_vertex hθ hv hcov))

end Face

end HigherCat.Bridge
