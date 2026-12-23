import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.DerivedGeometry.Etale
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Triangles under an object, read in a category

An edge between two objects of a slice under an object gives a commutative triangle in any
category to whose nerve the simplicial set maps.

## Main results

* `DerivedGeometry.exists_compStruct_slicePointEdge`: the triangles of an edge of a slice.
* `DerivedGeometry.homEquiv_map_slicePointEdge`: its triangle read in a category.
* `DerivedGeometry.exists_comp_mem_of_isAffineMorphismWith`: base change to the initial object.
* `DerivedGeometry.edgePoint e`: the object of the slice under the source given by an edge.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

variable {X : SSet.{u + 1}} {a : X _⦋0⦌}

/-- The image in the base of an edge of a slice. -/
noncomputable abbrev forgetEdge {v v' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌}
    (s : SSet.Edge v v') :=
  s.map (altSlice.forget (SSet.const a : Δ[0] ⟶ X))

/-- An edge of a slice under an object gives two triangles in the simplicial set, with a common
long side: the edges of the two points with the edge between their ends, and the edge of the
second point with the degenerate edge. -/
theorem exists_compStruct_slicePointEdge
    {v v' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (s : SSet.Edge v v') :
    ∃ D : SSet.Edge a ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ v'),
      Nonempty (SSet.Edge.CompStruct (slicePointEdge v) (forgetEdge s) D) ∧
        Nonempty (SSet.Edge.CompStruct (SSet.Edge.id a) (slicePointEdge v') D) := by
  let F := s.edge.1.1
  let pt {n : ℕ} : (Δ[0] : SSet.{u + 1}) _⦋n⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let one {n : ℕ} (f : Fin (n + 1) →o Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋n⦌ :=
    SSet.stdSimplex.objMk f
  -- the diagonal of the square
  let d : X _⦋1⦌ := F.app _ ((pt, one OrderHom.id), one OrderHom.id)
  let T₁ : X _⦋2⦌ := F.app _ ((pt, one ⟨![0, 0, 1], by decide⟩), one ⟨![0, 1, 1], by decide⟩)
  let T₂ : X _⦋2⦌ := F.app _ ((pt, one ⟨![0, 1, 1], by decide⟩), one ⟨![0, 0, 1], by decide⟩)
  have hv : v = (altSlice (SSet.const a : Δ[0] ⟶ X)).δ 1 s.edge := s.src_eq.symm
  have hv' : v' = (altSlice (SSet.const a : Δ[0] ⟶ X)).δ 0 s.edge := s.tgt_eq.symm
  have e₀₁ : (slicePointEdge v).edge =
      F.app _ ((pt, one ⟨![0, 0], by decide⟩), one OrderHom.id) := by
    refine (congrArg (fun w => (slicePointEdge w).edge) hv).trans ?_
    refine congrArg (F.app _) ?_
    apply Prod.ext
    · apply Prod.ext
      · exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
      · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have e₁₂ : (slicePointEdge v').edge =
      F.app _ ((pt, one ⟨![1, 1], by decide⟩), one OrderHom.id) := by
    refine (congrArg (fun w => (slicePointEdge w).edge) hv').trans ?_
    refine congrArg (F.app _) ?_
    apply Prod.ext
    · apply Prod.ext
      · exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
      · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  -- faces
  have hF : ∀ {n : ℕ} (i : Fin (n + 2)) (z : ((Δ[0] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}) _⦋n + 1⦌),
      X.δ i (F.app _ z) = F.app _ (((Δ[0] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}).δ i z) := fun i z =>
    (NatTrans.naturality_apply F _ z).symm
  have h₀ : ∀ {n : ℕ} (z : ((Δ[0] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}) _⦋n⦌),
      z.2 = one (OrderHom.const _ 0) → F.app _ z = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op a := by
    intro n z hz
    have h := congrFun (congrArg (fun g : (Δ[0] ⊗ Δ[1] : SSet.{u + 1}) ⟶ X =>
      (g.app (op ⦋n⦌) : _ → _)) s.edge.2.1) z.1
    have hz' : z = (ι₀ : (Δ[0] ⊗ Δ[1] : SSet.{u + 1}) ⟶ _).app _ z.1 :=
      Prod.ext rfl (hz.trans (SSet.stdSimplex.ext _ _ fun _ => rfl))
    exact (congrArg (F.app _) hz').trans h
  have h₁ : ∀ {n : ℕ} (z : ((Δ[0] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}) _⦋n⦌),
      z.2 = one (OrderHom.const _ 1) → F.app _ z = s.edge.1.2.app _ z.1.2 := by
    intro n z hz
    have h := congrFun (congrArg (fun g : (Δ[0] ⊗ Δ[1] : SSet.{u + 1}) ⟶ X =>
      (g.app (op ⦋n⦌) : _ → _)) s.edge.2.2) z.1
    have hz' : z = (ι₁ : (Δ[0] ⊗ Δ[1] : SSet.{u + 1}) ⟶ _).app _ z.1 :=
      Prod.ext rfl (hz.trans (SSet.stdSimplex.ext _ _ fun _ => rfl))
    exact (congrArg (F.app _) hz').trans h
  let D : SSet.Edge a ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ v') := SSet.Edge.mk d
    (by
      refine (hF 1 _).trans ((h₀ _ ?_).trans ?_)
      · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
      · exact congrArg (fun g => X.map g a) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
          |>.trans (by rw [op_id, Functor.map_id_apply]))
    (by
      refine (hF 0 _).trans ((h₁ _ ?_).trans ?_)
      · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
      · refine Eq.trans ?_ (congrArg ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _) hv').symm
        change _ = yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ s.edge.1.2)
        refine congrArg (s.edge.1.2.app _) ?_
        exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  let c₁ : SSet.Edge.CompStruct (slicePointEdge v) (forgetEdge s) D :=
    SSet.Edge.CompStruct.mk T₁
      ((hF 2 _).trans (Eq.trans (congrArg (F.app _) (by
        apply Prod.ext
        · apply Prod.ext
          · exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
          · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
        · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)) e₀₁.symm))
      ((hF 0 _).trans ((h₁ _ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)).trans
        (congrArg (s.edge.1.2.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))))
      ((hF 1 _).trans (congrArg (F.app _) (by
        apply Prod.ext
        · apply Prod.ext
          · exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
          · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
        · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
  let c₂ : SSet.Edge.CompStruct (SSet.Edge.id a) (slicePointEdge v') D :=
    SSet.Edge.CompStruct.mk T₂
      ((hF 2 _).trans ((h₀ _ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)).trans
        (congrArg (fun g => X.map g a) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))))
      ((hF 0 _).trans (Eq.trans (congrArg (F.app _) (by
        apply Prod.ext
        · apply Prod.ext
          · exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
          · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
        · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)) e₁₂.symm))
      ((hF 1 _).trans (congrArg (F.app _) (by
        apply Prod.ext
        · apply Prod.ext
          · exact SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
          · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
        · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
  exact ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩

/-- Under a map to the nerve of a category, an edge of a slice under an object gives a commutative
triangle. -/
theorem homEquiv_map_slicePointEdge {C : Type (u + 1)} [Category.{u} C] (G : X ⟶ nerve C)
    {v v' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (s : SSet.Edge v v') :
    nerve.homEquiv ((slicePointEdge v).map G) ≫ nerve.homEquiv ((forgetEdge s).map G) =
      nerve.homEquiv ((slicePointEdge v').map G) := by
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge s
  have k₁ := nerve.homEquiv_comp (c₁.map G)
  have k₂ := nerve.homEquiv_comp (c₂.map G)
  rw [SSet.Edge.map_id] at k₂
  exact k₁.trans (k₂.symm.trans ((congrArg (· ≫ _) (nerve.homEquiv_id (G.app _ a))).trans
    (Category.id_comp _)))

/-- An edge, as an object of the slice under its source. -/
noncomputable def edgePoint {X : SSet.{u + 1}} (e : X _⦋1⦌) :
    (altSlice (SSet.const (X.δ 1 e) : Δ[0] ⟶ X)) _⦋0⦌ :=
  ⟨⟨snd _ _ ≫ yonedaEquiv.symm e, SSet.const (X.δ 0 e)⟩, by
    constructor
    · rw [ι₀_snd_assoc, const_comp, comp_const]
      exact congrArg _ (δ_one_yonedaEquiv _).symm |>.trans (congrArg _ (by simp))
    · rw [ι₁_snd_assoc, const_comp, comp_const]
      exact congrArg _ (δ_zero_yonedaEquiv _).symm |>.trans (congrArg _ (by simp))⟩

/-- The edge carried by the object of an edge is that edge. -/
theorem slicePointEdge_edgePoint {X : SSet.{u + 1}} (e : X _⦋1⦌) :
    (slicePointEdge (edgePoint e)).edge = e := by
  refine Eq.trans (congrArg yonedaEquiv ?_) (Equiv.apply_symm_apply yonedaEquiv e)
  exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)

/-- A property of arrows that holds of the arrow of an edge of a nerve holds of the arrow between
its ends. -/
theorem nerve_homEquiv_of_edge {C : Type (u + 1)} [Category.{u} C]
    {P : ∀ {x y : C}, (x ⟶ y) → Prop} {x y : (nerve C) _⦋0⦌} (e : SSet.Edge x y)
    (h : P ((show ComposableArrows C 1 from e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2))))) :
    P (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact h

/-- A degenerate edge gives an invertible arrow in any category. -/
theorem isIso_app_σ_map {C : Type (u + 1)} [Category.{u} C] (G : X ⟶ nerve C) (x : X _⦋0⦌) :
    IsIso ((show ComposableArrows C 1 from G.app (op ⦋1⦌) (X.σ 0 x)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  rw [show G.app (op ⦋1⦌) (X.σ 0 x) = (nerve C).σ 0 (G.app _ x) from
    NatTrans.naturality_apply G _ x]
  exact inferInstanceAs (IsIso ((show ComposableArrows C 0 from G.app _ x).map (𝟙 (0 : Fin 1))))

/-- If the map from the affine of an object `y` of the slice under `a` has base changes in `S`,
and the arrows of edges in `S` have a property `P` that isomorphisms before them preserve, then
the arrow of `y` followed by some arrow with a map back has the property: the base change to `a`
itself is one. -/
theorem exists_comp_mem_of_isAffineMorphismWith [Quasicategory X] {C : Type (u + 1)}
    [Category.{u} C] (G : X ⟶ nerve C) (P : ∀ {x y : C}, (x ⟶ y) → Prop)
    (hP : ∀ {w x y : C} (i : w ⟶ x) [IsIso i] (f : x ⟶ y), P f → P (i ≫ f))
    (S : Set (X _⦋1⦌))
    (hS : ∀ e ∈ S, P ((show ComposableArrows C 1 from G.app _ e).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))))
    (y : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌)
    (h : IsAffineMorphismWith (altSlice.forget (SSet.const a : Δ[0] ⟶ X)) S
      (altSlice.forget (SSet.const y : Δ[0] ⟶ altSlice (SSet.const a : Δ[0] ⟶ X)))) :
    ∃ (W : C) (f : nerveEquiv (G.app _ ((altSlice.forget _).app _ y)) ⟶ W)
      (_ : W ⟶ nerveEquiv (G.app _ ((altSlice.forget _).app _ y))),
      P (nerve.homEquiv ((slicePointEdge y).map G) ≫ f) := by
  let Y := altSlice (SSet.const a : Δ[0] ⟶ X)
  let z : Y _⦋0⦌ := altSlice.coconeVertexOf (p := (SSet.const a : Δ[0] ⟶ X))
    (SSet.const a) a (comp_const _ _) (comp_const _ _)
  obtain ⟨c, hc, hsm⟩ := h.exists_initial z
  let fz := altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  have hz : IsHomInitial Y z := (HomInitial.isStronglyInitial_identity a).isHomInitial
  have hf := HomInitial.trivialFibrations_forget hz ∂Δ[0].ι (inferInstanceAs (Mono ∂Δ[0].ι))
  let idy := altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (SSet.const y) y (comp_const _ _) (comp_const _ _)
  have sq : CommSq (∂Δ[0].ι ≫ SSet.const (altSlice.coconeVertexOf
      (p := (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)) (SSet.const z) z (comp_const _ _)
        (comp_const _ _))) ∂Δ[0].ι fz (SSet.const ((altSlice.forget _).app _ idy)) := ⟨by ext⟩
  have hr : fz.app _ (yonedaEquiv sq.lift) = (altSlice.forget _).app _ idy := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right]
    exact SSet.yonedaEquiv_const _
  let F := pointFibreProduct (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) z
  let d : (F : SSet.{u + 1}) _⦋0⦌ := ⟨(idy, yonedaEquiv sq.lift), hr.symm⟩
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one c d
  obtain ⟨τ, hτ⟩ := hc 0 σ h₀
  obtain ⟨s⟩ : Nonempty (SSet.Edge c d) := h₀ ▸ h₁ ▸ (boundary_one_extension_iff σ).1 ⟨τ, hτ⟩
  let Q {v w : X _⦋0⦌} (e : SSet.Edge v w) := nerve.homEquiv (e.map G)
  have hz₁ : IsIso (Q (slicePointEdge z)) :=
    nerve_homEquiv_of_edge (P := fun {v w : C} (f : v ⟶ w) => IsIso f) _ (by
      have hd : (slicePointEdge z).edge = X.σ 0 a :=
        (congrArg SSet.yonedaEquiv (comp_const _ _)).trans
          (congrArg (fun g => X.map g a) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      rw [SSet.Edge.map_edge, hd]
      exact isIso_app_σ_map G a)
  have hzc : P (Q (forgetEdge (slicePointEdge c.1.2))) :=
    nerve_homEquiv_of_edge (P := P) _ (hS _ hsm)
  have hw : P (Q (slicePointEdge ((altSlice.forget _).app _ c.1.2))) :=
    (congrArg P (homEquiv_map_slicePointEdge G (slicePointEdge c.1.2))).mp (hP _ _ hzc)
  have hw' : P (Q (slicePointEdge ((altSlice.forget _).app _ c.1.1))) :=
    (congrArg (fun v => P (Q (slicePointEdge v))) c.2).mpr hw
  have hw'' : P (Q (slicePointEdge y) ≫ Q (forgetEdge (slicePointEdge c.1.1))) :=
    (congrArg P (homEquiv_map_slicePointEdge G (slicePointEdge c.1.1))).mpr hw'
  let t := forgetEdge ((s.map (F.ι ≫ fst _ _)).map
    (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)))
  have hid : (altSlice.forget _).app _ idy = y := SSet.yonedaEquiv_const _
  exact ⟨_, Q (forgetEdge (slicePointEdge c.1.1)),
    Q t ≫ eqToHom (congrArg (fun v => nerveEquiv (G.app _ ((altSlice.forget _).app _ v))) hid),
    hw''⟩

end DerivedGeometry
