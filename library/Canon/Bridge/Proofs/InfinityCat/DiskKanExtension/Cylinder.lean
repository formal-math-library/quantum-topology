/-
Cofinal cylinders from homotopies with coCartesian components.
-/
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Monoidal
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Transformation
import Canon.Bridge.Proofs.InfinityCat.SliceTrivialFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# Cofinal cylinders from homotopies

A homotopy with coCartesian components gives a cofinal cylinder of its component at a vertex as
soon as, on some family of simplices ending at the vertex, its ends are cofinal in the slices over
the ends of the component.  Cofinality is read through trivial fibrations to common bases and
through projections from products whose other factors are weakly contractible.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.3.

## Main results

* `SSet.isCofinal_of_trivialFibrations_comp`
* `SSet.trivialFibrations_mapTo_preimage`
* `SSet.IsCofinal.piProjection`
* `InfinityCat.DiskKanExtension.hasCofinalCylinder_of_homotopy`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open InfinityCat.Rectification (idPart)
open Canon.RelativeExtension

noncomputable section

namespace SSet

/-- A trivial fibration restricts to one over any subcomplex of its base. -/
theorem trivialFibrations_fromPreimage {E K : SSet.{u}} {q : E ⟶ K} (hq : trivialFibrations q)
    (A : K.Subcomplex) : trivialFibrations (A.fromPreimage q) := fun C D j hj ↦ ⟨fun {f g} sq ↦ by
  have := hq j hj
  have sq' : CommSq (f ≫ (A.preimage q).ι) j q (g ≫ A.ι) :=
    ⟨by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, Subcomplex.fromPreimage_ι]⟩
  exact ⟨⟨⟨Subcomplex.lift sq'.lift (by
    rintro m - ⟨x, rfl⟩
    change q.app m (sq'.lift.app m x) ∈ A.obj m
    rw [show q.app m (sq'.lift.app m x) = (g.app m x).1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right m) x]
    exact (g.app m x).2),
    (cancel_mono (A.preimage q).ι).1 (by rw [Category.assoc]; exact sq'.fac_left),
    (cancel_mono A.ι).1 (by rw [Category.assoc]; exact sq'.fac_right)⟩⟩⟩⟩

/-- A map between two trivial fibrations over one base is cofinal. -/
theorem isCofinal_of_trivialFibrations_comp {Z Z' T : SSet.{u}} {φ : Z ⟶ Z'} {g : Z' ⟶ T}
    (h : trivialFibrations (φ ≫ g)) (hg : trivialFibrations g) : IsCofinal φ := by
  obtain ⟨s, hs⟩ : ∃ s : T ⟶ Z, s ≫ φ ≫ g = 𝟙 T := by
    have := h (Subcomplex.ι (⊥ : T.Subcomplex)) (inferInstanceAs (Mono _))
    have sq : CommSq (Subcomplex.isInitialBot.to Z) (Subcomplex.ι (⊥ : T.Subcomplex)) (φ ≫ g)
        (𝟙 T) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  refine (isCofinal_of_rightAnodyne (rightAnodyne_of_section h hs)).of_comp
    (isCofinal_of_rightAnodyne (rightAnodyne_of_section hg ?_))
  rwa [Category.assoc]

/-- A map that lifts coordinate by coordinate is a right fibration. -/
theorem IsRightFibration_o.piMap {I : Type} {L L' : I → SSet.{u}} [HasProduct L] [HasProduct L']
    {g : ∀ i, L i ⟶ L' i} (hg : ∀ i, IsRightFibration_o (g i)) :
    IsRightFibration_o (Limits.Pi.map g) := fun n k hk ↦ ⟨fun {f h} sq ↦ by
  have := fun i ↦ hg i n k hk
  have sq' : ∀ i, CommSq (f ≫ Pi.π L i) Λ[n + 1, k].ι (g i) (h ≫ Pi.π L' i) := fun i ↦
    ⟨by rw [← sq.w_assoc, Category.assoc, Limits.Pi.map_π]⟩
  exact ⟨⟨⟨Pi.lift fun i ↦ (sq' i).lift,
    Pi.hom_ext _ _ fun i ↦ by simp [(sq' i).fac_left],
    Pi.hom_ext _ _ fun i ↦ by simp [(sq' i).fac_right]⟩⟩⟩⟩

/-- Along a right fibration the map of slices over a vertex restricts to a trivial fibration over
any subcomplex of the base. -/
theorem trivialFibrations_mapTo_preimage {W S : SSet.{u}} {F : W ⟶ S} (hF : IsRightFibration_o F)
    (a : W _⦋0⦌) (D : S.Subcomplex) {C : W.Subcomplex} (hC : C = D.preimage F)
    (h : Subcomplex.range ((C.preimage (overVertex.forget a)).ι ≫ overVertex.mapTo F a) ≤
      D.preimage (overVertex.forget (F.app _ a))) :
    trivialFibrations (Subcomplex.lift _ h :
      (C.preimage (overVertex.forget a) : SSet.{u}) ⟶
        (D.preimage (overVertex.forget (F.app _ a)) : SSet.{u})) := by
  subst hC
  have e : (D.preimage F).preimage (overVertex.forget a) =
      (D.preimage (overVertex.forget (F.app _ a))).preimage (overVertex.mapTo F a) := by
    refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ?_)
    exact iff_of_eq (congrArg (· ∈ D.obj m) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (overVertex.mapTo_forget F a) m) σ).symm)
  have key : ∀ (C' : (overVertex a).Subcomplex),
      C' = (D.preimage (overVertex.forget (F.app _ a))).preimage (overVertex.mapTo F a) →
        ∀ h' : Subcomplex.range (C'.ι ≫ overVertex.mapTo F a) ≤
          D.preimage (overVertex.forget (F.app _ a)),
          trivialFibrations (Subcomplex.lift (C'.ι ≫ overVertex.mapTo F a) h') := by
    rintro _ rfl h'
    have e' : Subcomplex.lift _ h' = (D.preimage (overVertex.forget (F.app _ a))).fromPreimage
        (overVertex.mapTo F a) := (cancel_mono (Subcomplex.ι _)).1 (by
      rw [Subcomplex.fromPreimage_ι]
      exact Subcomplex.lift_ι _ _)
    exact e' ▸ trivialFibrations_fromPreimage (trivialFibrations_mapTo hF a) _
  exact key _ e h

/-- The projection to a factor of a finite product is cofinal when the other factors are weakly
contractible. -/
theorem IsCofinal.piProjection {I : Type} [Finite I] (L : I → SSet.{u}) (i : I)
    (h : ∀ j, j ≠ i → IsCofinal (toPt_o (L j))) : IsCofinal (Pi.π L i) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  suffices ∀ (L : Fin n → SSet.{u}) (i : Fin n), (∀ j, j ≠ i → IsCofinal (toPt_o (L j))) →
      IsCofinal (Pi.π L i) by
    have key : ∀ k (hk : k = i), Pi.π L k ≫ eqToHom (congrArg L hk) = Pi.π L i := by
      rintro _ rfl
      simp
    have e' : Pi.π L i = (Pi.reindex e.symm L).inv ≫ Pi.π (L ∘ e.symm) (e i) ≫
        eqToHom (congrArg L (e.symm_apply_apply i)) := by
      rw [Pi.reindex_inv_π_assoc, key _ (e.symm_apply_apply i)]
    rw [e']
    exact (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)).comp
      ((this _ _ fun j hj ↦ h _ fun hc ↦ hj (by rw [← hc, e.apply_symm_apply])).comp
        (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)))
  clear h i L
  intro L i h
  let L' : Fin n → SSet.{u} := fun j ↦ if j = i then L i else Δ[0]
  have hi : L' i = L i := if_pos rfl
  have hne : ∀ {j}, j ≠ i → L' j = Δ[0] := fun hj ↦ if_neg hj
  let g : ∀ j, L j ⟶ L' j := fun j ↦
    if hj : j = i then eqToHom ((congrArg L hj).trans (if_pos hj).symm)
    else toPt_o (L j) ≫ eqToHom (hne hj).symm
  have hg : ∀ j, IsCofinal (g j) := fun j ↦ by
    dsimp only [g]
    split_ifs with hj
    · exact isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)
    · exact (h j hj).comp (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _))
  let r : L i ⟶ ∏ᶜ L' := Pi.lift fun j ↦
    if hj : j = i then eqToHom (if_pos hj).symm else toPt_o (L i) ≫ eqToHom (hne hj).symm
  have hr₁ : r ≫ Pi.π L' i = eqToHom hi.symm := by simp [r]
  have hr₂ : Pi.π L' i ≫ eqToHom hi ≫ r = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp [r]
    · refine (cancel_mono (eqToHom (hne hj))).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso (Pi.π L' i ≫ eqToHom hi) := ⟨r, by rw [Category.assoc]; exact hr₂, by
    rw [reassoc_of% hr₁, eqToHom_trans, eqToHom_refl]⟩
  have e : Pi.π L i = Limits.Pi.map g ≫ Pi.π L' i ≫ eqToHom hi := by
    simp [g]
  rw [e]
  exact (IsCofinal.piMap g hg).comp (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _))

end SSet

namespace InfinityCat.DiskKanExtension

variable {X : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {A : SSet.{u}}
  (h : A ⊗ Δ[1] ⟶ X)

/-- A homotopy with coCartesian components gives a cofinal cylinder of its component at a vertex
when its ends on some simplices ending there are cofinal in the slices over the ends. -/
theorem hasCofinalCylinder_of_homotopy (hc : ∀ v, IsCoCartesianEdge π (componentEdge h v))
    (a : A _⦋0⦌) {x y : X _⦋0⦌} (hx : value h a (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = x)
    (hy : value h a (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = y) {K : SSet.{u}}
    (j : K ⟶ SSet.overVertex a) (r₀ : K ⟶ (slice P x : SSet.{u}))
    (r₁ : K ⟶ (slice P y : SSet.{u}))
    (hr₀ : ∀ m σ, (r₀.app m σ).1.1 = value h (j.app m σ).1 (SimplexCategory.const _ ⦋1⦌ 0))
    (hr₁ : ∀ m σ, (r₁.app m σ).1.1 = value h (j.app m σ).1 (SimplexCategory.const _ ⦋1⦌ 1))
    (h₀ : SSet.IsCofinal r₀) (h₁ : SSet.IsCofinal r₁) :
    HasCofinalCylinder π P (componentEdge h a) := by
  have hj : ∀ {m : SimplexCategoryᵒᵖ} (σ : K.obj m) (i : Fin (m.unop.len + 1)) (v : Fin 2),
      P (value h (A.map (vertexMap i.castSucc).op (j.app m σ).1)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) := fun {m} σ i v ↦ by
    have key : ∀ {z : X _⦋0⦌} (r : K ⟶ (slice P z : SSet.{u})) (w : Fin 2),
        (∀ m σ, (r.app m σ).1.1 = value h (j.app m σ).1 (SimplexCategory.const _ ⦋1⦌ w)) →
          P (value h (A.map (vertexMap i.castSucc).op (j.app m σ).1)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ w)) := fun {z} r w hr ↦ by
      refine (congrArg P ?_).mp (forget_mem P (r.app m σ) i)
      refine (map_vertexMap (SSet.overVertex.initialFace m.unop) _ i).trans ?_
      exact (congrArg (fun t ↦ X.map _ t) (hr m σ)).trans (map_vertexMap_value h _ _ _)
    fin_cases v
    · exact key r₀ 0 hr₀
    · exact key r₁ 1 hr₁
  obtain ⟨T, H, hT, hH₀, hH₁, hH⟩ := exists_cylinder_of_homotopy (P := P) h a j hj
  obtain rfl : X.map (vertexMap (0 : Fin 2)).op (componentEdge h a) = x :=
    (map_componentEdge h a 0).trans hx
  obtain rfl : X.map (vertexMap (1 : Fin 2)).op (componentEdge h a) = y :=
    (map_componentEdge h a 1).trans hy
  have e₀ : T ≫ toSlice P (componentEdge h a) 0 = r₀ :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
      Subtype.ext (Subtype.ext ((hT m σ).trans (hr₀ m σ).symm))
  have e₁ : ι₁ ≫ H = r₁ :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
      Subtype.ext (Subtype.ext ((hH₁ m σ).trans (hr₁ m σ).symm))
  exact ⟨K, T, H, e₀ ▸ h₀, hH₀, e₁ ▸ h₁, fun k ↦ (congrArg (IsCoCartesianEdge π) (hH k)).mpr (hc _)⟩

/-- The disks in the slice over a vertex of a fibre are cofinal in the slice. -/
theorem isCofinal_fibreSliceIncl (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {s : NFin.{u} _⦋0⦌} (x : (fibre π s : SSet.{u}) _⦋0⦌) :
    SSet.IsCofinal (fibreSliceIncl π P x) := by
  have hx : π.app _ x.1 = s := (vertex_mem_fibre_iff _ _ _).1 x.2
  have e : fibreSliceIncl π P x = fibreSlicePartMap π P x hx ≫ (idPart π P x.1).ι := rfl
  rw [e]
  have := isIso_fibreSlicePartMap π P x hx
  exact (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)).comp (isCofinal_of_rightAnodyne
    (rightAnodyne_fibre_slicePart hπ (fun v ↦ isCoCartesianEdge_σ_zero hπ.1 v) hP))

end InfinityCat.DiskKanExtension
