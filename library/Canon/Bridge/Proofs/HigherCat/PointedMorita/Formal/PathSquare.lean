import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow

/-!
# Squares of paths of arrows

A path of points gives an arrow of the constant simplicial space. A path in the space of arrows
of a Segal space gives a commutative square in the homotopy category: its two arrows, and the
path arrows of the paths of their sources and of their targets.

## Main definitions and results

* `HigherCat.pathArrow`, `HigherCat.pathArrow_map`
* `HigherCat.HoPoint.comp_eq_comp_of_edgePath`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Arrow

variable {K L : SSet.{u}}

/-- The point at the given end of a path. -/
noncomputable abbrev pathEnd (P : Δ[1] ⟶ K) (i : Fin 2) : K _⦋0⦌ :=
  SSet.yonedaEquiv (intervalVertex i ≫ P)

/-- The arrow of the constant simplicial space of a path. -/
noncomputable def pathArrow (P : Δ[1] ⟶ K) : HoArrow (constSimplicialSpace K) :=
  ⟨pathEnd P 0, pathEnd P 1, SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint (constSimplicialSpace K) (pathEnd P 0) (SSet.const (pathEnd P 0)) P
      (SSet.comp_const _ _) (SSet.comp_const _ _) (eq_const_yonedaEquiv _)
      (eq_const_yonedaEquiv _)))⟩

/-- A map carries the arrow of a path to the arrow of its image. -/
theorem pathArrow_map (φ : K ⟶ L) (P : Δ[1] ⟶ K) :
    (pathArrow P).map (constSpaceMap φ) = pathArrow (P ≫ φ) := by
  have h : ∀ i, φ.app (op ⦋0⦌) (pathEnd P i) = pathEnd (P ≫ φ) i := fun i =>
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  refine (HoArrow.map_mk_pathPoint (constSpaceMap φ) (h 0) (h 1) _ _ _ _ _ _ _).trans ?_
  exact congrArg (fun c => (⟨_, _, SSet.π₀.mk (SSet.yonedaEquiv c)⟩ : HoArrow (constSimplicialSpace L)))
    (mapSpace.pathPoint_ext (h 0) ((SSet.const_comp _ _).trans (congrArg SSet.const (h 0))) rfl
      _ _ _ _ _ _ _ _)

end Arrow

namespace HoPoint

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {p q p' q' : HoPoint hZ}

omit hZ in
/-- The class of an edge goes along paths of its ends to its class with these paths. -/
theorem pathEquiv_mk_point_eq [SSet.KanComplex (Z _⦋1⦌)] [SSet.KanComplex (Z _⦋0⦌ ⊗ Z _⦋0⦌)]
    {x y x' y' : (Z _⦋0⦌) _⦋0⦌} (a : (Z _⦋1⦌) _⦋0⦌) (hx : edgeSource Z a = x)
    (hy : edgeTarget Z a = y) (P Q : Δ[1] ⟶ Z _⦋0⦌)
    (hP₀ : intervalVertex 0 ≫ P = SSet.const x) (hP₁ : intervalVertex 1 ≫ P = SSet.const x')
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const y) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const y') :
    mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ (SSet.π₀.mk (mapSpace.point Z a hx hy)) =
      SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Z a P Q (by rw [hP₀, hx]) hP₁
        (by rw [hQ₀, hy]) hQ₁)) := by
  subst hx hy
  exact mapSpace.pathEquiv_mk_ofEdge Z a P Q hP₀ hP₁ hQ₀ hQ₁

/-- **A path of edges is a commutative square.** The arrows of the paths of sources and of
targets of a path in the space of arrows intertwine the arrows of its two ends. -/
theorem comp_eq_comp_of_edgePath (γ : Δ[1] ⟶ Z _⦋1⦌) {a b : (Z _⦋1⦌) _⦋0⦌}
    (hγ₀ : intervalVertex 0 ≫ γ = SSet.const a) (hγ₁ : intervalVertex 1 ≫ γ = SSet.const b)
    (P Q : Δ[1] ⟶ Z _⦋0⦌) (hP : P = γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hQ : Q = γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (f : p ⟶ q) (hf : arrow f = HoArrow.ofEdge a) (g : p' ⟶ q') (hg : arrow g = HoArrow.ofEdge b)
    (u : p ⟶ p') (hu : arrow u = (pathArrow P).map (constMap Z))
    (v : q ⟶ q') (hv : arrow v = (pathArrow Q).map (constMap Z)) :
    f ≫ v = u ≫ g := by
  have : SSet.KanComplex (Z _⦋0⦌) := hZ.1 0
  have : SSet.KanComplex (Z _⦋1⦌) := hZ.1 1
  have : SSet.KanComplex (Z _⦋2⦌) := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  have ap : edgeSource Z a = p.point := (congrArg Sigma.fst hf).symm
  have bp : edgeSource Z b = p'.point := (congrArg Sigma.fst hg).symm
  have aq : edgeTarget Z a = q.point := (congrArg (fun w : HoArrow Z => w.tgt) hf).symm
  have bq : edgeTarget Z b = q'.point := (congrArg (fun w : HoArrow Z => w.tgt) hg).symm
  obtain rfl : f = SSet.π₀.mk (mapSpace.point Z a ap aq) :=
    arrow_injective (hf.trans (HoArrow.mk_point_eq_ofEdge a ap aq).symm)
  obtain rfl : g = SSet.π₀.mk (mapSpace.point Z b bp bq) :=
    arrow_injective (hg.trans (HoArrow.mk_point_eq_ofEdge b bp bq).symm)
  have hend : ∀ (j : Fin 2) (i : Fin 2) {e : (Z _⦋1⦌) _⦋0⦌},
      intervalVertex i ≫ γ = SSet.const e →
      intervalVertex i ≫ γ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SSet.const ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e) :=
    fun j i e he => by rw [← Category.assoc, he, SSet.const_comp]
  have hP₀ : intervalVertex 0 ≫ P = SSet.const p.point := by rw [hP, hend 0 0 hγ₀, ← ap]
  have hP₁ : intervalVertex 1 ≫ P = SSet.const p'.point := by rw [hP, hend 0 1 hγ₁, ← bp]
  have hQ₀ : intervalVertex 0 ≫ Q = SSet.const q.point := by rw [hQ, hend 1 0 hγ₀, ← aq]
  have hQ₁ : intervalVertex 1 ≫ Q = SSet.const q'.point := by rw [hQ, hend 1 1 hγ₁, ← bq]
  have hc : ∀ x : (Z _⦋0⦌) _⦋0⦌, ∀ i,
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  have pa : ∀ {s t : HoPoint hZ} (R : Δ[1] ⟶ Z _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ R = SSet.const s.point)
      (h₁ : intervalVertex 1 ≫ R = SSet.const t.point) (w : s ⟶ t),
      arrow w = (pathArrow R).map (constMap Z) →
      w = mapSpace.pathEquiv Z (SSet.const s.point) R (hc _ 0) (hc _ 1) h₀ h₁ (𝟙 s) := by
    intro s t R h₀ h₁ w hw
    refine arrow_injective (hw.trans ?_)
    have e₀ : pathEnd R 0 = s.point :=
      (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
    have e₁ : pathEnd R 1 = t.point :=
      (congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)
    refine (HoArrow.map_mk_pathPoint (constMap Z) ((constMap_app_zero_apply Z _).trans e₀)
      ((constMap_app_zero_apply Z _).trans e₁) _ _ _ _ _ _ _).trans ?_
    refine congrArg (fun c => (⟨s.point, t.point, c⟩ : HoArrow Z)) (Eq.trans ?_
      (pathEquiv_mk_point_eq _ (mapSpace.edgeSource_σ Z _) (mapSpace.edgeTarget_σ Z _)
        (SSet.const s.point) R (hc _ 0) (hc _ 1) h₀ h₁).symm)
    refine congrArg (fun c => SSet.π₀.mk (SSet.yonedaEquiv c))
      (mapSpace.pathPoint_ext ?_ ?_ ?_ _ _ _ _ _ _ _ _)
    · rw [e₀]
      exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => (Z.map k.op).app (op ⦋0⦌) s.point)
        (Subsingleton.elim _ _)
    · rw [constMap_app_zero, Category.comp_id, e₀]
    · rw [constMap_app_zero, Category.comp_id]
  have hu' := pa P hP₀ hP₁ u hu
  have hv' := pa Q hQ₀ hQ₁ v hv
  have key₁ := (isComposite_pathEquiv_iff Z (SSet.const p.point) (SSet.const q.point) Q
    (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) hQ₀ hQ₁ (SSet.π₀.mk (mapSpace.point Z a ap aq)) _ _).1
    (isComposite_idPoint_right Z (hZ.1 0) (SSet.π₀.mk (mapSpace.point Z a ap aq)))
  have key₂ := (isComposite_pathEquiv_iff Z (SSet.const p.point) P Q
    (hc _ 0) (hc _ 1) hP₀ hP₁ hQ₀ hQ₁ _ (SSet.π₀.mk (mapSpace.point Z a ap aq)) _).1
    (isComposite_idPoint_left Z (hZ.1 0) (SSet.π₀.mk (mapSpace.point Z a ap aq)))
  rw [Bridge.pathEquiv_mk_point Z (SSet.const a) (SSet.comp_const _ _) (SSet.comp_const _ _)
    ap aq ap aq _ _ (by rw [SSet.const_comp, ← ap]) (by rw [SSet.const_comp, ← aq])] at key₁
  rw [Bridge.pathEquiv_mk_point Z γ hγ₀ hγ₁ ap aq bp bq P Q hP hQ] at key₂
  rw [hu', hv']
  exact (composite_eq hZ key₁).trans (composite_eq hZ key₂).symm

end HoPoint

end HigherCat
