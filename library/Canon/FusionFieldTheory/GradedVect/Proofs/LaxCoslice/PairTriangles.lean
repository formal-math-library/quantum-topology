/-
Triangles of a complete Segal space with isomorphic pairs of short edges.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathClass
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.PointDetection

/-!
# Triangles with isomorphic composable pairs

The class of an arrow moved along paths of its ends is conjugated by the arrows of these paths.
In a complete Segal space isomorphisms are arrows of paths and triangles are determined by their
short edges, so two triangles whose short edges form isomorphic composable pairs of classes lie
in one path component.

## Main results

* `HigherCat.HoPoint.comp_pathEquiv_eq`: moving along paths is conjugation.
* `HigherCat.HoPoint.π₀_mk_triangle_eq`: triangles with isomorphic pairs.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherCat

section Fibre

variable {X Z : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Z]

/-- Transport along a path keeps the component of the first projection. -/
theorem hoPullback.π₀_fst_eq_of_pathEquiv (f : X ⟶ Z) (γ : Δ[1] ⟶ Z) {g₀ g₁ : Δ[0] ⟶ Z}
    (h₀ : g₀ ≫ 𝟙 Z = intervalVertex 0 ≫ γ) (h₁ : g₁ ≫ 𝟙 Z = intervalVertex 1 ≫ γ)
    {t : (hoPullback f g₀) _⦋0⦌} {t' : (hoPullback f g₁) _⦋0⦌}
    (h : hoPullback.pathEquiv f γ h₀ h₁ (SSet.π₀.mk t) = SSet.π₀.mk t') :
    SSet.π₀.mk ((hoPullback.fst f g₀).app (op ⦋0⦌) t) =
      SSet.π₀.mk ((hoPullback.fst f g₁).app (op ⦋0⦌) t') := by
  have := congrArg (SSet.mapπ₀ (hoPullback.fst f γ)) ((hoPullback.pathEquiv_eq_iff ..).1 h)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hoPullback.map_fst, hoPullback.map_fst,
    Category.comp_id, Category.comp_id] at this
  simpa [SSet.mapπ₀_mk] using this

end Fibre

namespace HoPoint

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {p q r p' q' r' : HoPoint hZ}

open FusionFieldTheory.RotationSphere in
/-- **Moving along paths is conjugation** by the arrows of the paths. -/
theorem comp_pathEquiv_eq [SSet.KanComplex (Z _⦋1⦌)] [SSet.KanComplex (Z _⦋0⦌ ⊗ Z _⦋0⦌)]
    (P Q : Δ[1] ⟶ Z _⦋0⦌) (hP₀ : intervalVertex 0 ≫ P = SSet.const p.point)
    (hP₁ : intervalVertex 1 ≫ P = SSet.const p'.point)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const q.point)
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const q'.point) (f : p ⟶ q) {u : p ⟶ p'} {v : q ⟶ q'}
    (hu : arrow u = (pathArrow P).map (constMap Z)) (hv : arrow v = (pathArrow Q).map (constMap Z))
    {g : p' ⟶ q'} (hg : g = mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ f) :
    u ≫ g = f ≫ v := by
  have : SSet.KanComplex (Z _⦋0⦌) := hZ.1 0
  have : SSet.KanComplex (Z _⦋2⦌) := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  have hc : ∀ (x : (Z _⦋0⦌) _⦋0⦌) (i : Fin 2),
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  have hcc : ∀ {a b : HoPoint hZ} (w : a ⟶ b), mapSpace.pathEquiv Z (SSet.const a.point)
      (SSet.const b.point) (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) w = w := fun w =>
    CobordismLow.DimensionOne.pathEquiv_of_const _ _ _ (by ext : 1 <;> simp) _ _ w
  let k : p ⟶ q' := mapSpace.pathEquiv Z (SSet.const p.point) Q (hc _ 0) (hc _ 1) hQ₀ hQ₁ f
  have hu' := (arrow_eq_pathEquiv_id P hP₀ hP₁ u hu).symm
  have hv' := (arrow_eq_pathEquiv_id Q hQ₀ hQ₁ v hv).symm
  have congr₃ : ∀ {a b c : HoPoint hZ} {x x' : a ⟶ b} {y y' : b ⟶ c} {z z' : a ⟶ c}, x = x' →
      y = y' → z = z' → IsComposite Z x y z → IsComposite Z x' y' z' := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl h
    exact h
  have h₁ := (isComposite_pathEquiv_iff Z (SSet.const p.point) (SSet.const q.point) Q
    (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) hQ₀ hQ₁ f (𝟙 q) f).1
    (isComposite_idPoint_right Z (hZ.1 0) f)
  have h₂ := (isComposite_pathEquiv_iff Z (SSet.const p.point) P Q
    (hc _ 0) (hc _ 1) hP₀ hP₁ hQ₀ hQ₁ (𝟙 p) f f).1
    (isComposite_idPoint_left Z (hZ.1 0) f)
  exact (composite_eq hZ (congr₃ hu' hg.symm (rfl : _ = k) h₂)).trans
    (composite_eq hZ (congr₃ (hcc f) hv' (rfl : _ = k) h₁)).symm

/-- **Triangles with isomorphic pairs of short edges lie in one component** of a complete Segal
space: the isomorphisms are arrows of paths, along which the triangle moves. -/
theorem π₀_mk_triangle_eq (hc : IsCompleteSegalSpace Z) {s s' : (Z _⦋2⦌) _⦋0⦌}
    {f : p ⟶ q} {g : q ⟶ r} {f' : p' ⟶ q'} {g' : q' ⟶ r'}
    (hf : arrow f = HoArrow.ofEdge ((Z.δ 2).app (op ⦋0⦌) s))
    (hg : arrow g = HoArrow.ofEdge ((Z.δ 0).app (op ⦋0⦌) s))
    (hf' : arrow f' = HoArrow.ofEdge ((Z.δ 2).app (op ⦋0⦌) s'))
    (hg' : arrow g' = HoArrow.ofEdge ((Z.δ 0).app (op ⦋0⦌) s'))
    (a₀ : p ≅ p') (m : q ≅ q') (a₁ : r ≅ r') (h₁ : f ≫ m.hom = a₀.hom ≫ f')
    (h₂ : g ≫ a₁.hom = m.hom ≫ g') : SSet.π₀.mk s = SSet.π₀.mk s' := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  have hpath : ∀ {a b : HoPoint hZ} (w : a ⟶ b) [IsIso w], ∃ P : Δ[1] ⟶ Z _⦋0⦌,
      intervalVertex 0 ≫ P = SSet.const a.point ∧ intervalVertex 1 ≫ P = SSet.const b.point ∧
        arrow w = (pathArrow P).map (constMap Z) := by
    intro a b w _
    obtain ⟨u, hs, ht, hu⟩ := isPath_of_isIso hc w
    obtain ⟨P, hP₀, hP₁, hP⟩ := exists_pathArrow_eq u
    exact ⟨P, hP₀.trans (congrArg SSet.const hs), hP₁.trans (congrArg SSet.const ht),
      hu.symm.trans (congrArg (HoArrow.map _) hP.symm)⟩
  obtain ⟨P, hP₀, hP₁, hP⟩ := hpath a₀.hom
  obtain ⟨M, hM₀, hM₁, hM⟩ := hpath m.hom
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := hpath a₁.hom
  have ef : mapSpace.pathEquiv Z P M hP₀ hP₁ hM₀ hM₁ f = f' :=
    (cancel_epi a₀.hom).1 ((comp_pathEquiv_eq P M hP₀ hP₁ hM₀ hM₁ f hP hM rfl).trans h₁)
  have eg : mapSpace.pathEquiv Z M Q hM₀ hM₁ hQ₀ hQ₁ g = g' :=
    (cancel_epi m.hom).1 ((comp_pathEquiv_eq M Q hM₀ hM₁ hQ₀ hQ₁ g hM hQ rfl).trans h₂)
  have hx : triangleVertex Z s 0 = p.point :=
    ((edgeSource_δ Z s 2).symm.trans (congrArg (fun w : HoArrow Z => w.src) hf).symm)
  have hy : triangleVertex Z s 1 = q.point :=
    ((edgeTarget_δ Z s 2).symm.trans (congrArg (fun w : HoArrow Z => w.tgt) hf).symm)
  have hz : triangleVertex Z s 2 = r.point :=
    ((edgeTarget_δ Z s 0).symm.trans (congrArg (fun w : HoArrow Z => w.tgt) hg).symm)
  have hx' : triangleVertex Z s' 0 = p'.point :=
    ((edgeSource_δ Z s' 2).symm.trans (congrArg (fun w : HoArrow Z => w.src) hf').symm)
  have hy' : triangleVertex Z s' 1 = q'.point :=
    ((edgeTarget_δ Z s' 2).symm.trans (congrArg (fun w : HoArrow Z => w.tgt) hf').symm)
  have hz' : triangleVertex Z s' 2 = r'.point :=
    ((edgeTarget_δ Z s' 0).symm.trans (congrArg (fun w : HoArrow Z => w.tgt) hg').symm)
  have hγ : ∀ i : Fin 2, intervalVertex i ≫ lift P (lift M Q) =
      lift (intervalVertex i ≫ P) (lift (intervalVertex i ≫ M) (intervalVertex i ≫ Q)) :=
    fun i => by rw [comp_lift, comp_lift]
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (hoPullback.pathEquiv _ (lift P (lift M Q))
    (g₁ := lift (SSet.const p'.point) (lift (SSet.const q'.point) (SSet.const r'.point)))
    (g₀ := lift (SSet.const p.point) (lift (SSet.const q.point) (SSet.const r.point)))
    (by rw [hγ, hP₀, hM₀, hQ₀, Category.comp_id]) (by rw [hγ, hP₁, hM₁, hQ₁, Category.comp_id])
    (SSet.π₀.mk (compSpace.point Z s hx hy hz)))
  have pe : ∀ {e : (Z _⦋1⦌) _⦋0⦌} {a b : HoPoint hZ} {w : a ⟶ b}
      (_ : arrow w = HoArrow.ofEdge e) (hs : edgeSource Z e = a.point)
      (ht : edgeTarget Z e = b.point), w = SSet.π₀.mk (mapSpace.point Z e hs ht) :=
    fun h hs ht => arrow_injective (h.trans (HoArrow.mk_point_eq_ofEdge _ hs ht).symm)
  have hfirst : SSet.π₀.mk ((compSpace.first Z p'.point q'.point r'.point).app (op ⦋0⦌) t) =
      SSet.π₀.mk (mapSpace.point Z ((Z.δ 2).app (op ⦋0⦌) s') ((edgeSource_δ Z s' 2).trans hx')
        ((edgeTarget_δ Z s' 2).trans hy')) := by
    refine ((hoPullback.pathEquiv_mk_app_map _ _ _ _ _ (lift P M)
      (g₀' := lift (SSet.const p.point) (SSet.const q.point)) (by simp [hP₀, hM₀])
      (g₁' := lift (SSet.const p'.point) (SSet.const q'.point)) (by simp [hP₁, hM₁]) (Z.δ 2)
      (lift (fst _ _) (snd _ _ ≫ fst _ _)) _ (by simp) (compSpace.first_comm Z _ _ _)
      (compSpace.first_comm Z _ _ _) ht.symm).symm).trans ?_
    refine Eq.trans ?_ (pe hf' _ _)
    exact (congrArg _ ((congrArg SSet.π₀.mk (compSpace.first_point Z s hx hy hz)).trans
      (pe hf _ _).symm)).trans ef
  have hsecond : SSet.π₀.mk ((compSpace.second Z p'.point q'.point r'.point).app (op ⦋0⦌) t) =
      SSet.π₀.mk (mapSpace.point Z ((Z.δ 0).app (op ⦋0⦌) s') ((edgeSource_δ Z s' 0).trans hy')
        ((edgeTarget_δ Z s' 0).trans hz')) := by
    refine ((hoPullback.pathEquiv_mk_app_map _ _ _ _ _ (lift M Q)
      (g₀' := lift (SSet.const q.point) (SSet.const r.point)) (by simp [hM₀, hQ₀])
      (g₁' := lift (SSet.const q'.point) (SSet.const r'.point)) (by simp [hM₁, hQ₁]) (Z.δ 0)
      (snd _ _) _ (by simp) (compSpace.second_comm Z _ _ _)
      (compSpace.second_comm Z _ _ _) ht.symm).symm).trans ?_
    refine Eq.trans ?_ (pe hg' _ _)
    exact (congrArg _ ((congrArg SSet.π₀.mk (compSpace.second_point Z s hx hy hz)).trans
      (pe hg _ _).symm)).trans eg
  have key : SSet.π₀.mk t = SSet.π₀.mk (compSpace.point Z s' hx' hy' hz') := by
    have hb : IsWeakEquivalence (lift (compSpace.first Z p'.point q'.point r'.point)
        (compSpace.second Z p'.point q'.point r'.point)) :=
      isWeakEquivalence_lift_hoPullback_map_δ Z hZ.isHomotopyPullback_δ.isWeakEquivalence_lift
        _ _ _ _
    refine hb.bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    exact π₀_mk_prod_eq (hfirst.trans (congrArg SSet.π₀.mk
        (compSpace.first_point Z s' hx' hy' hz').symm))
      (hsecond.trans (congrArg SSet.π₀.mk (compSpace.second_point Z s' hx' hy' hz').symm))
  have h := hoPullback.π₀_fst_eq_of_pathEquiv _ _ _ _ (ht.symm.trans key)
  have hfst : ∀ {x y z} (w : (Z _⦋2⦌) _⦋0⦌) (hx : triangleVertex Z w 0 = x)
      (hy : triangleVertex Z w 1 = y) (hz : triangleVertex Z w 2 = z),
      (hoPullback.fst _ _).app (op ⦋0⦌) (compSpace.point Z w hx hy hz) = w := fun w _ _ _ => by
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
  rwa [hfst, hfst] at h

end HoPoint

end HigherCat
