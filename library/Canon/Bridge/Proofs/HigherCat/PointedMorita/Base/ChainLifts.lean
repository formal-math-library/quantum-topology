import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainPins
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow

/-!
# Cells of the pinned space over arrows of the given space

For a Segal space in both directions, an arrow between images of pinned simplices lifts to a cell
as soon as it lifts on a face and on the remaining vertex, and then with the given cell on that
face; a cell with invertible image and face is invertible; and paths lift to paths.

## Main results

* `HigherCat.Bridge.exists_pinned_point`, `exists_pinned_transport`
* `HigherCat.Bridge.exists_cell_lift`, `isIso_of_isIso_pinnedι`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

/-- A path with a given end lifts along a Kan fibration from a point over it. -/
theorem exists_path_lift_at {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (i : Fin 2) (e : Δ[0] ⟶ E)
    (β : Δ[1] ⟶ B) (h : intervalVertex i ≫ β = e ≫ p) :
    ∃ γ : Δ[1] ⟶ E, intervalVertex i ≫ γ = e ∧ γ ≫ p = β := by
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const (Δ[0] : SSet.{u}) i
  have hlp : HasLiftingProperty (SSet.horn.{u} 1 i).ι p :=
    SSet.anodyneExtensions.horn_ι i _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  let t : (Λ[1, i] : SSet.{u}) ⟶ E := SSet.stdSimplex.isTerminalObj₀.from _ ≫ e
  have hι : (SSet.horn.{u} 1 i).ι =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex i := by
    refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·) hc)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact Eq.symm ((congrArg (· ≫ _) (hornOne_hom_ext i _ _)).trans (Category.id_comp _))
  have sq : CommSq t (SSet.horn.{u} 1 i).ι p β :=
    ⟨by rw [hι, Category.assoc, Category.assoc, h]⟩
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  have := congrArg (c ≫ ·) sq.fac_left
  rw [← Category.assoc, hc] at this
  exact this.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp e)))

/-- An arrow of a constant simplicial space lifts along a Kan fibration from a point over its
source, with ends in one path component. -/
theorem exists_constSpace_arrow_lift {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (e : HoArrow (constSimplicialSpace B)) (x : E _⦋0⦌) (hx : p.app (op ⦋0⦌) x = e.src) :
    ∃ g : HoArrow (constSimplicialSpace E), g.src = x ∧ g.map (constSpaceMap p) = e ∧
      SSet.π₀.mk g.tgt = SSet.π₀.mk x := by
  obtain ⟨x₀, y₀, k⟩ := e
  obtain rfl : p.app (op ⦋0⦌) x = x₀ := hx
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective k
  obtain ⟨c, P, Q, hP₀, hP₁, hQ₀, hQ₁, hk⟩ :=
    mapSpace.exists_eq_pathPoint (constSimplicialSpace B) (SSet.yonedaEquiv.symm k)
  obtain rfl : k = SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace B) c P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hk
  obtain ⟨P', hP'₁, hP'⟩ := exists_path_lift_at p 1 (SSet.const x) P
    (hP₁.trans (SSet.const_comp x p).symm)
  obtain ⟨c', hc'⟩ : ∃ c', intervalVertex 0 ≫ P' = SSet.const c' := ⟨_, eq_const_yonedaEquiv _⟩
  have hc : p.app (op ⦋0⦌) c' = c := by
    refine eq_of_const_eq ?_
    rw [← SSet.const_comp, ← hc', Category.assoc, hP']
    exact hP₀
  obtain ⟨Q', hQ'₀, hQ'⟩ := exists_path_lift_at p 0 (SSet.const c') Q
    (hQ₀.trans (((SSet.const_comp c' p).trans (congrArg SSet.const hc)).symm))
  obtain ⟨y, hy⟩ : ∃ y, intervalVertex 1 ≫ Q' = SSet.const y := ⟨_, eq_const_yonedaEquiv _⟩
  have hy₀ : p.app (op ⦋0⦌) y = y₀ := by
    refine eq_of_const_eq ?_
    rw [← SSet.const_comp, ← hy, Category.assoc, hQ', hQ₁]
  refine ⟨⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace E) c' P' Q' hc'
    hP'₁ hQ'₀ hy))⟩, rfl, ?_, ?_⟩
  · refine (HoArrow.map_mk_pathPoint (constSpaceMap p) rfl hy₀ c' P' Q' hc' hP'₁ hQ'₀ hy).trans
      (congrArg (fun t => (⟨p.app (op ⦋0⦌) x, y₀, SSet.π₀.mk (SSet.yonedaEquiv t)⟩ :
        HoArrow (constSimplicialSpace B))) ?_)
    exact mapSpace.pathPoint_ext hc hP' hQ' _ _ _ _ _ _ _ _
  · change SSet.π₀.mk y = SSet.π₀.mk x
    have e₁ := π₀_mk_intervalVertex_comp Q' 1 0
    have e₂ := π₀_mk_intervalVertex_comp P' 0 1
    rw [hy, hQ'₀] at e₁
    rw [hc', hP'₁] at e₂
    simp only [SSet.yonedaEquiv_const] at e₁ e₂
    exact e₁.trans e₂

/-- A morphism of a product is invertible when its two images are. -/
theorem HoPoint.isIso_of_map_prod {M L : SimplicialObject SSet.{u}} (hM : IsSegalSpace M)
    (hL : IsSegalSpace L) {hML : IsSegalSpace (M ⊗ L)} {p q : HoPoint hML} (k : p ⟶ q)
    (h₁ : ((HoPoint.arrow k).map (fst M L)).IsIso)
    (h₂ : ((HoPoint.arrow k).map (snd M L)).IsIso) : IsIso k := by
  let F := HoPoint.map (hZ := hML) (hZ' := hM) (fst M L)
  let G := HoPoint.map (hZ := hML) (hZ' := hL) (snd M L)
  have : IsIso (F.map k) := (HoPoint.isIso_iff _).2 h₁
  have : IsIso (G.map k) := (HoPoint.isIso_iff _).2 h₂
  obtain ⟨r, rs, rt, r₁, r₂⟩ := HoArrow.exists_map_fst_snd (HoPoint.arrow (inv (F.map k)))
    (HoPoint.arrow (inv (G.map k))) (x := q.point) (y := p.point) rfl rfl rfl rfl
  obtain ⟨r, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hML) r (p := q) (q := p) rs rt
  have e₁ : F.map r = inv (F.map k) := HoPoint.arrow_injective r₁
  have e₂ : G.map r = inv (G.map k) := HoPoint.arrow_injective r₂
  have key : ∀ {x : HoPoint hML} (a : x ⟶ x), F.map a = 𝟙 _ → G.map a = 𝟙 _ → a = 𝟙 x :=
    fun {x} a ha hb => HoPoint.arrow_injective (HoArrow.eq_of_map_fst_snd rfl rfl
      ((congrArg HoPoint.arrow (ha.trans (F.map_id x).symm)))
      ((congrArg HoPoint.arrow (hb.trans (G.map_id x).symm))))
  exact ⟨r, key _ (by simp [e₁]) (by simp [e₂]), key _ (by simp [e₁]) (by simp [e₂])⟩

namespace Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Pins of the vertices of a simplex give a pinned simplex. -/
theorem exists_pinned_point {n : ℕ} (z : levelPoint Y n)
    (x : Fin (n + 1) → levelPoint (pinned Y) 0)
    (h : ∀ v, mapPoint (pinnedι Y) (x v) = levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) z) :
    ∃ s : levelPoint (pinned Y) n, mapPoint (pinnedι Y) s = z ∧
      ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) s = x v := by
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋n⦌) (b := op ⦋0⦌) (SSet.const z)
    (fun v => (SSet.const (x v) : Δ[0] ⟶ _)) fun v => by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (h v)
  obtain ⟨s, rfl⟩ : ∃ s, φ = SSet.const s := ⟨_, eq_const_yonedaEquiv _⟩
  simp only [SSet.const_comp] at hφ hv
  exact ⟨s, eq_of_const_eq hφ, fun v => eq_of_const_eq (hv v)⟩

/-- A pinned simplex is determined by its image and its pinned vertices. -/
theorem pinned_point_ext {n : ℕ} {s t : levelPoint (pinned Y) n}
    (h : mapPoint (pinnedι Y) s = mapPoint (pinnedι Y) t)
    (hv : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) s =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) t) : s = t := by
  refine eq_of_const_eq (pinned_hom_ext (Y := Y) (T := Δ[0]) (a := op ⦋n⦌) (b := op ⦋0⦌) ?_
    fun v => ?_)
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const h
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hv v)

/-- A path in a level lifts to a path of pinned simplices from a point over its source. -/
theorem exists_pinned_transport {n : ℕ} (s : levelPoint (pinned Y) n)
    (e : HoArrow (constSimplicialSpace ((Y _⦋n⦌) _⦋0⦌))) (hs : e.src = mapPoint (pinnedι Y) s) :
    ∃ (t : levelPoint (pinned Y) n) (c : (isPinned_pinned hrows hcols).Cell s t),
      (HoPoint.arrow c).map ((pinnedι Y).app (op ⦋n⦌)) = e.map (constMap (Y _⦋n⦌)) ∧
        IsIso c ∧ mapPoint (pinnedι Y) t = e.tgt ∧ SSet.π₀.mk t = SSet.π₀.mk s := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have := kanComplex_vertexPower (op ⦋n⦌) ((Y _⦋0⦌) _⦋0⦌)
  have : Fibration (((pinnedι Y).app (op ⦋n⦌)).app (op ⦋0⦌)) :=
    @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app (op ⦋n⦌)).app (op ⦋0⦌))
      (((markLeg Y).app (op ⦋n⦌)).app (op ⦋0⦌))
      (@kanComplex_vertexPower _ _ (discrete_kanComplex (levelPoint Y 0))) this
  obtain ⟨g, gs, hg, gπ⟩ :=
    exists_constSpace_arrow_lift (((pinnedι Y).app (op ⦋n⦌)).app (op ⦋0⦌)) e s hs.symm
  obtain ⟨c, hc, hp⟩ := HoPoint.exists_isPath
    (hZ := (isPinned_pinned hrows hcols).segal n) g (p := ⟨s⟩) (q := ⟨g.tgt⟩) gs rfl
  refine ⟨g.tgt, c, ?_, hp.isIso, congrArg HoArrow.tgt hg, gπ⟩
  rw [hc, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, hg]

/-- Cells between objects are invertible. -/
theorem isIso_cell_zero {x y : levelPoint (pinned Y) 0}
    (c : (isPinned_pinned hrows hcols).Cell x y) : IsIso c := by
  have h := isMarked_pinned hrows hcols
  obtain ⟨i⟩ := h.nonempty_iso_of_mark_eq
    (IsMarked.mark_eq_of_π₀_eq (pinnedMark Y) (h.π₀_eq_of_cell c))
  rw [(isPinned_pinned hrows hcols).cell_zero_eq c i.hom]
  infer_instance

section Face

variable {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : Fin (n + 1))

/-- A face and a vertex of the rows. -/
noncomputable def faceVertexMap (W : SimplicialObject (SimplicialObject SSet.{u})) :
    W _⦋n⦌ ⟶ W _⦋m⦌ ⊗ W _⦋0⦌ :=
  lift (W.map θ.op) (W.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op)

/-- Forgetting pins on a face and a vertex. -/
noncomputable def faceVertexι :
    (pinned Y) _⦋m⦌ ⊗ (pinned Y) _⦋0⦌ ⟶ Y _⦋m⦌ ⊗ Y _⦋0⦌ :=
  (pinnedι Y).app (op ⦋m⦌) ⊗ₘ (pinnedι Y).app (op ⦋0⦌)

variable {θ v}

include hrows in
/-- The squares of forgetting pins are homotopy pullbacks at every level. -/
theorem isHomotopyPullback_faceVertexMap (hθ : Function.Injective θ.toOrderHom)
    (hv : ∀ w, θ.toOrderHom w ≠ v) (hcov : ∀ w, w = v ∨ ∃ w', θ.toOrderHom w' = w)
    (b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((pinnedι Y).app (op ⦋n⦌)).app b) ((faceVertexMap θ v (pinned Y)).app b)
      ((faceVertexMap θ v Y).app b) (faceVertexι.app b) :=
  isHomotopyPullback_pinned_face_vertex (a := op ⦋n⦌) (a' := op ⦋m⦌) (b := b) (θ := θ) (v := v)
    hrows hθ hv hcov

variable {s t : levelPoint (pinned Y) n}

/-- An arrow between the images of pinned simplices lifts with a given cell on a face, once the
images of that cell and of a cell on the last vertex agree with it. -/
theorem exists_cell_lift (hθ : Function.Injective θ.toOrderHom) (hv : ∀ w, θ.toOrderHom w ≠ v)
    (hcov : ∀ w, w = v ∨ ∃ w', θ.toOrderHom w' = w) (u : HoArrow (Y _⦋n⦌))
    (hs : u.src = mapPoint (pinnedι Y) s) (ht : u.tgt = mapPoint (pinnedι Y) t)
    {s₁ t₁ : levelPoint (pinned Y) m} (h₁ : levelMap θ s = s₁) (h₁' : levelMap θ t = t₁)
    (f : (isPinned_pinned hrows hcols).Cell s₁ t₁)
    (hf : (HoPoint.arrow f).map ((pinnedι Y).app (op ⦋m⦌)) = u.map (Y.map θ.op))
    {s₀ t₀ : levelPoint (pinned Y) 0} (h₀ : levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) s = s₀)
    (h₀' : levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) t = t₀)
    (g : (isPinned_pinned hrows hcols).Cell s₀ t₀)
    (hg : (HoPoint.arrow g).map ((pinnedι Y).app (op ⦋0⦌)) =
      u.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op)) :
    ∃ w : (isPinned_pinned hrows hcols).Cell s t,
      (HoPoint.arrow w).map ((pinnedι Y).app (op ⦋n⦌)) = u ∧
        (isPinned_pinned hrows hcols).face θ h₁ h₁' w = f := by
  subst h₁ h₁' h₀ h₀'
  have hW := isPinned_pinned hrows hcols
  obtain ⟨β, βs, βt, β₁, β₂⟩ := HoArrow.exists_map_fst_snd (HoPoint.arrow f) (HoPoint.arrow g)
    (x := ((faceVertexMap θ v (pinned Y)).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (y := ((faceVertexMap θ v (pinned Y)).app (op ⦋0⦌)).app (op ⦋0⦌) t) rfl rfl rfl rfl
  have e : u.map (faceVertexMap θ v Y) = β.map faceVertexι := by
    refine HoArrow.eq_of_map_fst_snd ?_ ?_ ?_ ?_
    · rw [HoArrow.src_map, HoArrow.src_map, hs, βs]
      exact congrArg (fun k => (k.app (op ⦋0⦌)) s)
        (isHomotopyPullback_faceVertexMap hrows hθ hv hcov (op ⦋0⦌)).1
    · rw [HoArrow.tgt_map, HoArrow.tgt_map, ht, βt]
      exact congrArg (fun k => (k.app (op ⦋0⦌)) t)
        (isHomotopyPullback_faceVertexMap hrows hθ hv hcov (op ⦋0⦌)).1
    · rw [HoArrow.map_map, HoArrow.map_map, faceVertexMap, faceVertexι, lift_fst, tensorHom_fst,
        ← HoArrow.map_map, β₁, hf]
    · rw [HoArrow.map_map, HoArrow.map_map, faceVertexMap, faceVertexι, lift_snd, tensorHom_snd,
        ← HoArrow.map_map, β₂, hg]
  have hP := isSegalSpace_pinned_row hrows
  obtain ⟨w, ws, wt, w₁, w₂⟩ := HoArrow.exists_lift_of_cover (hP _).kanComplex_obj
    (hrows _).kanComplex_obj
    (isSegalSpace_tensor (hP (op ⦋m⦌)) (hP (op ⦋0⦌))).kanComplex_obj
    (isSegalSpace_tensor (hrows (op ⦋m⦌)) (hrows (op ⦋0⦌))).kanComplex_obj
    (isHomotopyPullback_faceVertexMap hrows hθ hv hcov) s t u β hs ht βs βt e
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal n) w (p := ⟨s⟩) (q := ⟨t⟩) ws wt
  refine ⟨w, w₁, HoPoint.arrow_injective ?_⟩
  rw [hW.arrow_face, ← β₁, ← w₂, HoArrow.map_map, faceVertexMap, lift_fst]

/-- A cell with invertible image and invertible face is invertible. -/
theorem isIso_of_isIso_pinnedι (hθ : Function.Injective θ.toOrderHom)
    (hv : ∀ w, θ.toOrderHom w ≠ v) (hcov : ∀ w, w = v ∨ ∃ w', θ.toOrderHom w' = w)
    (w : (isPinned_pinned hrows hcols).Cell s t)
    (h₁ : ((HoPoint.arrow w).map ((pinnedι Y).app (op ⦋n⦌))).IsIso)
    [IsIso ((isPinned_pinned hrows hcols).face θ rfl rfl w)] : IsIso w := by
  have hW := isPinned_pinned hrows hcols
  have hP := isSegalSpace_pinned_row hrows
  refine HoPoint.isIso_of_cover (hW.segal n) (hrows _)
    (isSegalSpace_tensor (hP (op ⦋m⦌)) (hP (op ⦋0⦌)))
    (isSegalSpace_tensor (hrows (op ⦋m⦌)) (hrows (op ⦋0⦌)))
    (isHomotopyPullback_faceVertexMap hrows hθ hv hcov) w ((HoPoint.isIso_iff _).2 h₁) ?_
  set f := hW.face θ (rfl : levelMap θ s = _) (rfl : levelMap θ t = _) w with hf
  set g := hW.face (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (rfl : levelMap _ s = _)
    (rfl : levelMap _ t = _) w with hg
  have : IsIso g := isIso_cell_zero hrows hcols g
  refine HoPoint.isIso_of_map_prod (hP (op ⦋m⦌)) (hP (op ⦋0⦌)) _ ?_ ?_
  · have e : HoArrow.map (fst _ _) (HoPoint.arrow ((HoPoint.map (hZ := hW.segal n)
        (hZ' := isSegalSpace_tensor (hP (op ⦋m⦌)) (hP (op ⦋0⦌)))
        (faceVertexMap θ v (pinned Y))).map w)) = HoPoint.arrow f := by
      rw [HoPoint.arrow_map, HoArrow.map_map, faceVertexMap, lift_fst, hf, hW.arrow_face]
    rw [e]
    exact (HoPoint.isIso_iff f).1 inferInstance
  · have e : HoArrow.map (snd _ _) (HoPoint.arrow ((HoPoint.map (hZ := hW.segal n)
        (hZ' := isSegalSpace_tensor (hP (op ⦋m⦌)) (hP (op ⦋0⦌)))
        (faceVertexMap θ v (pinned Y))).map w)) = HoPoint.arrow g := by
      rw [HoPoint.arrow_map, HoArrow.map_map, faceVertexMap, lift_snd, hg, hW.arrow_face]
    rw [e]
    exact (HoPoint.isIso_iff g).1 inferInstance

end Face

end Bridge

end HigherCat
