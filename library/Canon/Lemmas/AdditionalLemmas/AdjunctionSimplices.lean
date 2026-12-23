import Canon.Lemmas.AdditionalLemmas.AdjunctionGrid
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Marked
import Canon.Lemmas.HigherCat.EdgeNaturality
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Adjunctions from simplices

A map from a bisimplicial space `X` to a pinned space sends a 4-simplex of `X` to one that presents
an adjunction as soon as `X` has cells between its triangles that look like a unit and counits with
invertible zigzags. Invertible means here: in the component of a degenerate cell.

## Main results

* `AdditionalLemmas.isAdjunctionCell_of_simplices`: the criterion.
* `AdditionalLemmas.isAdjunctionCell_of_pinned`: the same for maps to spaces that need not be pinned.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat
  FurtherTheory.FusionLoops.HigherCat.Bridge

namespace AdditionalLemmas

section Path

variable {Z Z' : SimplicialObject SSet.{u}} {x y : (Z _⦋0⦌) _⦋0⦌}

/-- The arrow of the homotopy category given by an arrow `e` with a path from its source. -/
noncomputable def arrowFrom (e : (Z _⦋1⦌) _⦋0⦌) (q : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (edgeSource Z e))
    (h₁ : intervalVertex 1 ≫ q = SSet.const x) (hy : edgeTarget Z e = y) : HoArrow Z :=
  ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Z e q (SSet.const y) h₀ h₁
    (by rw [SSet.comp_const, hy]) (SSet.comp_const _ _)))⟩

/-- The image of an arrow with a path. -/
theorem map_arrowFrom (φ : Z ⟶ Z') (e : (Z _⦋1⦌) _⦋0⦌) (q : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (edgeSource Z e))
    (h₁ : intervalVertex 1 ≫ q = SSet.const x) (hy : edgeTarget Z e = y) :
    (arrowFrom e q h₀ h₁ hy).map φ =
      arrowFrom ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) (q ≫ φ.app (op ⦋0⦌))
        (by rw [← Category.assoc, h₀, SSet.const_comp, edgeSource_map])
        (by rw [← Category.assoc, h₁, SSet.const_comp]) (by rw [edgeTarget_map, hy]) := by
  refine congrArg (fun c => (⟨_, _, c⟩ : HoArrow Z')) ((SSet.mapπ₀_mk _ _).trans ?_)
  refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ ?_))
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
  · exact SSet.const_comp _ _
  · exact Category.comp_id _
  · rw [pathSpace.ofHom_map, lift_map, SSet.const_comp]

/-- An invertible arrow with a path from its source is invertible. -/
theorem isIso_arrowFrom (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) {e : (Z _⦋1⦌) _⦋0⦌}
    (he : IsInvertible Z e) (q : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (edgeSource Z e))
    (h₁ : intervalVertex 1 ≫ q = SSet.const x) (hy : edgeTarget Z e = y) :
    (arrowFrom e q h₀ h₁ hy).IsIso := by
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := (isInvertible_iff_pathPoint Z hZ e q (SSet.const y) h₀ h₁
    (by rw [SSet.comp_const, hy]) (SSet.comp_const _ _)).1 he
  exact ⟨⟨⟨_, _, g⟩, _, _, _, _, _, _, hg, rfl, rfl, rfl⟩,
    ⟨⟨_, _, h⟩, _, _, _, _, _, _, hh, rfl, rfl, rfl⟩⟩

/-- Let the first short side of a triangle be moved to `c` by a path of arrows, and let the long
side be invertible. Then `c` followed by the second short side, with the path of targets, is
invertible. -/
theorem exists_isComposite_arrowFrom (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (t : (Z _⦋2⦌) _⦋0⦌)
    {b c : (Z _⦋1⦌) _⦋0⦌} {A : Δ[1] ⟶ Z _⦋1⦌} {q : Δ[1] ⟶ Z _⦋0⦌}
    (hb : (Z.δ 0).app (op ⦋0⦌) t = b) (hd : IsInvertible Z ((Z.δ 1).app (op ⦋0⦌) t))
    (h₀ : intervalVertex 0 ≫ A = SSet.const ((Z.δ 2).app (op ⦋0⦌) t))
    (h₁ : intervalVertex 1 ≫ A = SSet.const c)
    (hq : A ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = q) (hx : edgeTarget Z c = x)
    (hq₀ hq₁) (hy : edgeTarget Z b = y) :
    ∃ z, HoArrow.IsIso z ∧
      HoArrow.IsComposite (HoArrow.ofEdge c) (arrowFrom (x := x) b q hq₀ hq₁ hy) z := by
  subst hb hq hx
  have hs₁ : intervalVertex 1 ≫ A ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const (edgeSource Z c) := by
    rw [← Category.assoc, h₁, SSet.const_comp]
  have v₀ : intervalVertex 0 ≫ A ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const (triangleVertex Z t 0) := by
    rw [← Category.assoc, h₀, SSet.const_comp]
    exact congrArg SSet.const (edgeSource_δ Z t 2)
  have v₁ := hq₀.trans (congrArg SSet.const (edgeSource_δ Z t 0))
  have v₂ : intervalVertex 0 ≫ (SSet.const y : Δ[1] ⟶ Z _⦋0⦌) = SSet.const (triangleVertex Z t 2) :=
    (SSet.comp_const _ _).trans (congrArg SSet.const (hy.symm.trans (edgeTarget_δ Z t 0)))
  refine ⟨arrowFrom (x := edgeSource Z c) ((Z.δ 1).app (op ⦋0⦌) t) _
    (v₀.trans (congrArg SSet.const (edgeSource_δ Z t 1).symm)) hs₁
    ((edgeTarget_δ Z t 1).trans ((edgeTarget_δ Z t 0).symm.trans hy)), isIso_arrowFrom hZ hd ..,
    _, _, _, _, _, _, ⟨SSet.yonedaEquiv (compSpace.pathPoint Z t _ _ (SSet.const y) v₀ hs₁ v₁
    hq₁ v₂ (SSet.comp_const _ _)), ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (compSpace.pathPoint_first Z t _ _ _ _ _ _ _ _ _)))).trans ?_
    refine (SSet.π₀.sound (edgeOfEndpoints (mapSpace.arrowEdge Z A hs₁ hq₁)
      (mapSpace.vertex_zero_comp_arrowEdge hs₁ hq₁ h₀)
      (mapSpace.vertex_one_comp_arrowEdge hs₁ hq₁ h₁ rfl rfl))).trans ?_
    exact congrArg SSet.π₀.mk (mapSpace.yonedaEquiv_pathPoint_const Z c rfl rfl)
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (compSpace.pathPoint_second Z t _ _ _ _ _ _ _ _ _)))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (compSpace.pathPoint_composite Z t _ _ _ _ _ _ _ _ _)))

end Path

variable {X W : SimplicialObject (SimplicialObject SSet.{u})}

variable (X) in
/-- A cell between edges lies in the component of a degenerate cell. -/
def IsIdleCell (e : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ x : levelPoint X 1, SSet.π₀.mk e = SSet.π₀.mk (((X _⦋1⦌).σ 0).app (op ⦋0⦌) x)

/-- **Adjunctions from simplices.** Let `ω` be a 4-simplex of `X` with cells `α` to `ω₁₃₄`, `β` from
`ω₁₂₄`, `γ` to `ω₀₁₃` and `δ` from a triangle joined to `ω₀₂₃` by a path `p`. One short side of each
is idle, the other one is a cup for `α` and `γ`, the same for both, and a cap for `β` and `δ`. The
long sides of `α` and `β` are the short sides of a triangle `τ` with an idle long side. The long
side of `δ` is the second short side of such a triangle `τ'`, whose first short side is joined to
the long side of `γ` by a path `u` along the long side of `p`. Then every map to a pinned space
sends `ω` to a 4-simplex that presents an adjunction. -/
theorem isAdjunctionCell_of_simplices (hW : IsPinned W) (Ψ : X ⟶ W) {ω : levelPoint X 4}
    {α β γ δ : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌} {τ τ' : ((X _⦋1⦌) _⦋2⦌) _⦋0⦌} {p : ((X _⦋2⦌) _⦋0⦌) _⦋1⦌}
    {u : ((X _⦋1⦌) _⦋1⦌) _⦋1⦌}
    (hα : edgeTarget (X _⦋2⦌) α = triangleOf X ω 1 3 4)
    (hβ : edgeSource (X _⦋2⦌) β = triangleOf X ω 1 2 4)
    (hγ : edgeTarget (X _⦋2⦌) γ = triangleOf X ω 0 1 3)
    (hγα : ((X.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) γ = ((X.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) α)
    (hα₀ : IsIdleCell X (((X.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) α))
    (hβ₂ : IsIdleCell X (((X.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) β))
    (hγ₂ : IsIdleCell X (((X.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) γ))
    (hδ₀ : IsIdleCell X (((X.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) δ))
    (hτ₂ : ((X _⦋1⦌).δ 2).app (op ⦋0⦌) τ = ((X.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) α)
    (hτ₀ : ((X _⦋1⦌).δ 0).app (op ⦋0⦌) τ = ((X.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) β)
    (hτ₁ : IsIdleCell X (((X _⦋1⦌).δ 1).app (op ⦋0⦌) τ))
    (hτ'₀ : ((X _⦋1⦌).δ 0).app (op ⦋0⦌) τ' = ((X.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) δ)
    (hτ'₁ : IsIdleCell X (((X _⦋1⦌).δ 1).app (op ⦋0⦌) τ'))
    (hp₁ : ((X _⦋2⦌) _⦋0⦌).δ 1 p = edgeSource (X _⦋2⦌) δ)
    (hp₀ : ((X _⦋2⦌) _⦋0⦌).δ 0 p = triangleOf X ω 0 2 3)
    (hu₁ : ((X _⦋1⦌) _⦋1⦌).δ 1 u = ((X _⦋1⦌).δ 2).app (op ⦋0⦌) τ')
    (hu₀ : ((X _⦋1⦌) _⦋1⦌).δ 0 u = ((X.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) γ)
    (hup : ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) u =
      ((X.δ 1).app (op ⦋0⦌)).app (op ⦋1⦌) p)
    (hη : SSet.π₀.mk (edgeSource (X _⦋1⦌) (((X.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) α)) =
      SSet.π₀.mk (edgeOf X ω 1 1))
    (hε : SSet.π₀.mk (edgeTarget (X _⦋1⦌) (((X.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) δ)) =
      SSet.π₀.mk (edgeOf X ω 2 2))
    (hε' : SSet.π₀.mk (edgeTarget (X _⦋1⦌) (((X.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) β)) =
      SSet.π₀.mk (edgeOf X ω 2 2)) :
    AdmitsAdjoints.IsAdjunctionCell W (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) := by
  have hK : ∀ a m : ℕ, SSet.KanComplex ((W _⦋a⦌) _⦋m⦌) := fun a => (hW.segal a).1
  let ψ : ∀ {a b l : ℕ}, ((X _⦋a⦌) _⦋b⦌) _⦋l⦌ → ((W _⦋a⦌) _⦋b⦌) _⦋l⦌ := fun {a b l} e =>
    ((Ψ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋l⦌) e
  have nat : ∀ {a c b l : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (e : ((X _⦋a⦌) _⦋b⦌) _⦋l⦌),
      ((W.map θ.op).app (op ⦋b⦌)).app (op ⦋l⦌) (ψ e) =
        ψ (((X.map θ.op).app (op ⦋b⦌)).app (op ⦋l⦌) e) := fun {a c b l} θ e =>
    (congrArg (fun t => (t.app (op ⦋b⦌)).app (op ⦋l⦌) e) (Ψ.naturality θ.op)).symm
  have nat' : ∀ {a b c l : ℕ} (θ : ⦋c⦌ ⟶ ⦋b⦌) (e : ((X _⦋a⦌) _⦋b⦌) _⦋l⦌),
      ((W _⦋a⦌).map θ.op).app (op ⦋l⦌) (ψ e) = ψ (((X _⦋a⦌).map θ.op).app (op ⦋l⦌) e) :=
    fun {a b c l} θ e =>
    (congrArg (fun t => t.app (op ⦋l⦌) e) ((Ψ.app (op ⦋a⦌)).naturality θ.op)).symm
  have nat'' : ∀ {a b l m : ℕ} (θ : ⦋m⦌ ⟶ ⦋l⦌) (e : ((X _⦋a⦌) _⦋b⦌) _⦋l⦌),
      ((W _⦋a⦌) _⦋b⦌).map θ.op (ψ e) = ψ (((X _⦋a⦌) _⦋b⦌).map θ.op e) := fun {a b l m} θ e =>
    (NatTrans.naturality_apply ((Ψ.app (op ⦋a⦌)).app (op ⦋b⦌)) θ.op e).symm
  have path : ∀ {a b : ℕ} {e f : ((X _⦋a⦌) _⦋b⦌) _⦋0⦌}, SSet.π₀.mk e = SSet.π₀.mk f →
      SSet.π₀.mk (ψ e) = SSet.π₀.mk (ψ f) := fun {a b e f} h =>
    (SSet.mapπ₀_mk ((Ψ.app (op ⦋a⦌)).app (op ⦋b⦌)) e).symm.trans
      ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))
  have idle : ∀ {e : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌}, IsIdleCell X e → IsInvertible (W _⦋1⦌) (ψ e) := by
    rintro e ⟨x, hx⟩
    refine (isInvertible_congr_of_π₀_mk_eq (hK 1) ((path hx).trans (congrArg SSet.π₀.mk ?_))).2
      (isInvertible_degenerate (W _⦋1⦌) (ψ x))
    exact (nat' (SimplexCategory.σ 0) x).symm
  have short : ∀ {i : Fin 3} {e : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌},
      (HoArrow.ofEdge (ψ e)).map (W.δ i) =
        HoArrow.ofEdge (ψ (((X.δ i).app (op ⦋1⦌)).app (op ⦋0⦌) e)) := fun {i e} =>
    (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge (nat (SimplexCategory.δ i) e))
  have start : ∀ {a b : ℕ} (e : ((W _⦋a⦌) _⦋b⦌) _⦋1⦌), intervalVertex 0 ≫ SSet.yonedaEquiv.symm e =
      SSet.const (((W _⦋a⦌) _⦋b⦌).δ 1 e) := fun e =>
    intervalVertex_zero_comp_edge (SSet.Edge.mk e rfl rfl)
  have stop : ∀ {a b : ℕ} (e : ((W _⦋a⦌) _⦋b⦌) _⦋1⦌), intervalVertex 1 ≫ SSet.yonedaEquiv.symm e =
      SSet.const (((W _⦋a⦌) _⦋b⦌).δ 0 e) := fun e =>
    intervalVertex_one_comp_edge (SSet.Edge.mk e rfl rfl)
  have iso : ∀ {x y : levelPoint W 1}, SSet.π₀.mk x = SSet.π₀.mk y →
      ∃ z : HoArrow (W _⦋1⦌), z.IsIso ∧ z.src = x ∧ z.tgt = y := by
    intro x y h
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hW.segal 1) (p := ⟨x⟩) (q := ⟨y⟩) h
    have h₁ := isComposite_arrow i.hom i.inv
    have h₂ := isComposite_arrow i.inv i.hom
    rw [Iso.hom_inv_id] at h₁
    rw [Iso.inv_hom_id] at h₂
    exact ⟨HoPoint.arrow i.hom, ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩, rfl, rfl⟩
  have tri : ∀ i j k : Fin 5, triangleOf W (ψ ω) i j k = ψ (triangleOf X ω i j k) := fun i j k =>
    nat _ ω
  refine isAdjunctionCell_of_grid hW (α := HoArrow.ofEdge (ψ α)) (β := HoArrow.ofEdge (ψ β))
    (γ := HoArrow.ofEdge (ψ γ)) (δ := arrowFrom (x := triangleOf W (ψ ω) 0 2 3) (ψ δ)
      (SSet.yonedaEquiv.symm (ψ p)) ?_ ?_ rfl) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [start]
    refine congrArg SSet.const ((nat'' (SimplexCategory.δ 1) p).trans ?_)
    exact (congrArg ψ hp₁).trans (nat' _ δ).symm
  · rw [stop]
    exact congrArg SSet.const ((nat'' (SimplexCategory.δ 0) p).trans
      ((congrArg ψ hp₀).trans (tri ..).symm))
  · exact (nat' _ α).trans ((congrArg ψ hα).trans (tri ..).symm)
  · exact (nat' _ β).trans ((congrArg ψ hβ).trans (tri ..).symm)
  · exact (nat' _ γ).trans ((congrArg ψ hγ).trans (tri ..).symm)
  · exact short ▸ (HoArrow.isIso_ofEdge_iff _).2 (idle hα₀)
  · exact short ▸ (HoArrow.isIso_ofEdge_iff _).2 (idle hβ₂)
  · exact short ▸ (HoArrow.isIso_ofEdge_iff _).2 (idle hγ₂)
  · rw [map_arrowFrom]
    exact isIso_arrowFrom (hK 1) ((nat (SimplexCategory.δ 0) δ).symm ▸ idle hδ₀) ..
  · refine ⟨HoArrow.ofEdge (ψ (((X _⦋1⦌).δ 1).app (op ⦋0⦌) τ)),
      (HoArrow.isIso_ofEdge_iff _).2 (idle hτ₁), ?_⟩
    rw [short, short, ← hτ₂, ← hτ₀]
    have h := HoArrow.isComposite_of_triangle (ψ τ)
    rwa [show ((W _⦋1⦌).δ 2).app (op ⦋0⦌) (ψ τ) = _ from nat' _ τ,
      show ((W _⦋1⦌).δ 0).app (op ⦋0⦌) (ψ τ) = _ from nat' _ τ,
      show ((W _⦋1⦌).δ 1).app (op ⦋0⦌) (ψ τ) = _ from nat' _ τ] at h
  · rw [short, map_arrowFrom]
    refine exists_isComposite_arrowFrom (hK 1) (ψ τ') (A := SSet.yonedaEquiv.symm (ψ u)) ?_ ?_ ?_ ?_
      ?_ ?_ _ _ _
    · exact (nat' _ τ').trans ((congrArg ψ hτ'₀).trans (nat _ δ).symm)
    · exact (nat' (SimplexCategory.δ 1) τ').symm ▸ idle hτ'₁
    · refine (start _).trans (congrArg SSet.const ((nat'' (SimplexCategory.δ 1) u).trans ?_))
      exact (congrArg ψ hu₁).trans (nat' _ τ').symm
    · exact (stop _).trans (congrArg SSet.const ((nat'' (SimplexCategory.δ 0) u).trans
        (congrArg ψ hu₀)))
    · refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_
        (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm ((nat' _ u).trans ((congrArg ψ hup).trans
        (nat _ p).symm))
    · refine (congrArg (edgeTarget (W _⦋1⦌)) (nat (SimplexCategory.δ 1) γ).symm).trans
        ((edgeTarget_map (W.δ 1) (ψ γ)).trans ((congrArg _ ((nat' _ γ).trans
          ((congrArg ψ hγ).trans (tri ..).symm))).trans ?_))
      exact (IsPinned.levelMap_δ_one _ (by decide) (by decide)).trans
        (IsPinned.levelMap_δ_one _ (by decide) (by decide)).symm
  · rw [short, short, hγα]
    obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1)
      (HoArrow.ofEdge (ψ (((X.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) α))) (p := ⟨_⟩) (q := ⟨_⟩) rfl rfl
    have h := isComposite_arrow (𝟙 _) f
    rw [Category.id_comp, hf] at h
    exact ⟨_, HoArrow.isIso_id _, h⟩
  · refine iso ?_
    rw [short]
    refine (congrArg SSet.π₀.mk (nat _ ω)).trans ((path hη).symm.trans (congrArg SSet.π₀.mk ?_))
    exact (nat' _ _).symm
  · refine iso ((congrArg SSet.π₀.mk ?_).trans ((path hε).trans
      (congrArg SSet.π₀.mk (nat _ ω).symm)))
    exact (edgeTarget_map (W.δ 2) (ψ δ)).symm.trans ((congrArg (edgeTarget (W _⦋1⦌))
      (nat (SimplexCategory.δ 2) δ)).trans (nat' _ _))
  · refine iso ((congrArg SSet.π₀.mk ?_).trans ((path hε').trans
      (congrArg SSet.π₀.mk (nat _ ω).symm)))
    rw [short]
    exact nat' _ _

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A map `Θ` to a Segal space in both directions sends a 4-simplex to one that presents an
adjunction, if all maps to pinned spaces do and the vertices of `X` can be marked. -/
theorem isAdjunctionCell_of_pinned (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {S : X ⟶ pinned X}
    (hS : S ≫ pinnedι X = 𝟙 X) (Θ : X ⟶ Y) {ω : levelPoint X 4}
    (h : ∀ {W : SimplicialObject (SimplicialObject SSet.{u})} (_ : IsPinned W) (Ψ : X ⟶ W),
      AdmitsAdjoints.IsAdjunctionCell W (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)) :
    AdmitsAdjoints.IsAdjunctionCell Y (((Θ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) := by
  have e : (S ≫ pinnedMap Θ) ≫ pinnedι Y = Θ := by
    have h : pinnedMap Θ ≫ pinnedι Y = pinnedι X ≫ Θ :=
      NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => hoPullback.map_fst _ _ _
        (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality Θ))
        (congrArg (fun t => (t.app a).app b) (markLeg_naturality Θ))))
    rw [Category.assoc, h, ← Category.assoc, hS, Category.id_comp]
  have := UnitCounitCell.map (pinnedι Y) (h (isPinned_pinned hrows hcols) (S ≫ pinnedMap Θ))
  exact congrArg (fun t => ((t.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) e ▸ this

end AdditionalLemmas
