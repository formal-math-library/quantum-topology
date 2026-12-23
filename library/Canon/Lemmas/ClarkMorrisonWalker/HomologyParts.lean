/-
The parts of the homology of a diagram under bases and homotopy equivalences.
-/
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.ClarkMorrisonWalker.HomologyGrading
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# The quantum parts of the homology of diagrams

A basis of homogeneous classes spans each part by its members of that degree, and a homotopy
equivalence of degree zero carries the parts onto the parts.

## Main results

* `ClarkMorrisonWalker.eq_span_of_isInternal`: the parts of a homogeneous basis.
* `ClarkMorrisonWalker.nonempty_homologyPart_equiv`: parts under a homotopy equivalence.
* `ClarkMorrisonWalker.isHomogeneous_of_chainEntry`: homogeneity from the entries between states.
* `ClarkMorrisonWalker.DisorientedSurface.degree_carry`: transport keeps the degree.
-/

noncomputable section

open CategoryTheory BarNatan

namespace ClarkMorrisonWalker

section module

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [DecidableEq κ]

/-- In an internal direct sum smaller submodules with the whole as their sum are the summands. -/
theorem eq_of_le_of_iSup_eq_top {P Q : κ → Submodule R M} (hP : DirectSum.IsInternal P)
    (hle : ∀ j, Q j ≤ P j) (htop : ⨆ j, Q j = ⊤) (j : κ) : Q j = P j := by
  refine le_antisymm (hle j) fun y hy => ?_
  have hy' : y ∈ Q j ⊔ ⨆ (k) (_ : k ≠ j), Q k :=
    (iSup_split_single Q j).symm.trans htop ▸ Submodule.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy'
  have hc0 : c = 0 := Submodule.disjoint_def.1 (iSupIndep_def.1 hP.submodule_iSupIndep j) c
    ((Submodule.add_mem_iff_right _ (hle j ha)).1 hy) (iSup₂_mono (fun k _ => hle k) hc)
  rwa [hc0, add_zero]

/-- The summands of an internal direct sum with a homogeneous basis are spanned by the members
of their degree. -/
theorem eq_span_of_isInternal {P : κ → Submodule R M} (hP : DirectSum.IsInternal P)
    (b : Module.Basis ι R M) (f : ι → κ) (hb : ∀ v, b v ∈ P (f v)) (j : κ) :
    P j = Submodule.span R (b '' {v | f v = j}) := by
  refine (eq_of_le_of_iSup_eq_top hP (Q := fun k => Submodule.span R (b '' {v | f v = k}))
    (fun k => Submodule.span_le.2 ?_) (eq_top_iff.2 ?_) j).symm
  · rintro _ ⟨v, rfl, rfl⟩
    exact hb v
  · rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_iSup_of_mem (f v) (Submodule.subset_span ⟨v, rfl, rfl⟩)

/-- Where one member of a homogeneous basis has the degree `f v`, the summand of that degree is
free of rank one. -/
theorem nonempty_equiv_of_isInternal {P : κ → Submodule R M} (hP : DirectSum.IsInternal P)
    (b : Module.Basis ι R M) {f : ι → κ} (hf : Function.Injective f) (hb : ∀ v, b v ∈ P (f v))
    (v : ι) : Nonempty (P (f v) ≃ₗ[R] R) := by
  have h : P (f v) = R ∙ b v := by
    rw [eq_span_of_isInternal hP b f hb, show {w | f w = f v} = {v} from
      Set.ext fun w => hf.eq_iff, Set.image_singleton]
  refine ⟨(LinearEquiv.ofBijective ((b.coord v).comp (P (f v)).subtype) ⟨?_, ?_⟩)⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ hx)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ hy)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at e
    exact Subtype.ext (congrArg (fun c : R => c • b v) e)
  · exact fun r => ⟨⟨r • b v, Submodule.smul_mem _ r (hb v)⟩, by simp⟩

end module

variable {R : Type} [CommRing R] {ω : Rˣ} {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
  {s : ∀ r, (C.X r).ι → ℤ} {s' : ∀ r, (C'.X r).ι → ℤ}

/-- A homotopy equivalence of degree zero gives isomorphisms of the parts. -/
theorem nonempty_homologyPart_equiv {φ : C ⟶ C'} (hφ : IsHomogeneous φ s s' 0)
    (e : HomotopyEquiv C C') (he : e.hom = φ) {r : ℤ}
    (hC : DirectSum.IsInternal fun j => homologyPart C s r j)
    (hC' : DirectSum.IsInternal fun j => homologyPart C' s' r j) (j : ℤ) :
    Nonempty (homologyPart C s r j ≃ₗ[R] homologyPart C' s' r j) := by
  subst he
  let i : (khFunctor R ω r).obj C ≅ (khFunctor R ω r).obj C' :=
    { hom := (khFunctor R ω r).map e.hom
      inv := (khFunctor R ω r).map e.inv
      hom_inv_id := by
        rw [← Functor.map_comp, khFunctor_map_eq_of_homotopy e.homotopyHomInvId, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [← Functor.map_comp, khFunctor_map_eq_of_homotopy e.homotopyInvHomId, CategoryTheory.Functor.map_id] }
  let F := i.toLinearEquiv
  have h : ∀ k, (homologyPart C s r k).map F.toLinearMap = homologyPart C' s' r k :=
    eq_of_le_of_iSup_eq_top hC'
      (fun k => (hφ.map_homologyPart_le r k).trans_eq (by rw [add_zero]))
      (by rw [← Submodule.map_iSup, hC.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.2 F.surjective])
  exact ⟨(F.submoduleMap _).trans (LinearEquiv.ofEq _ _ (h j))⟩

/-- A chain map between the complexes of diagrams is homogeneous when its entries between states
of one height are. -/
theorem isHomogeneous_of_chainEntry {X Y : OrientedTangleDiagram []}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {n : ℤ}
    (h : ∀ a a', Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a →
      chainEntry φ a a' ∈ DisCob.ofDegree R ω
        (n + X.toCode.1.stateShift X.toCode.2 a - Y.toCode.1.stateShift Y.toCode.2 a')
        (X.toCode.1.disorientedSmoothing X.toCode.2 a)
        (Y.toCode.1.disorientedSmoothing Y.toCode.2 a')) :
    IsHomogeneous φ (recordShifts R ω X) (recordShifts R ω Y) n := by
  rintro r ⟨a, rfl⟩ ⟨a', ha'⟩
  have e : chainEntry φ a a' = φ.f (X.toCode.1.stateHeight X.toCode.2 a) ⟨a, rfl⟩ ⟨a', ha'⟩ :=
    dif_pos ha'
  exact Eq.mp (congrArg (· ∈ DisCob.ofDegree R ω _ _ _) e) (h a a' ha')

namespace DisorientedSurface

variable {S S' T T' : DisorientedSmoothing}

/-- A surface carried along isomorphisms of smoothings keeps its degree. -/
theorem degree_carry (Y : DisorientedSurface S T) (σ : SmoothingIso S S')
    (τ : SmoothingIso T T') : (Y.carry σ τ).degree = Y.degree := by
  have h : Nat.card {m : EndMark S' T' // m.isEntry = true} =
      Nat.card {m : EndMark S T // m.isEntry = true} :=
    Nat.card_congr ((σ.endMark τ).subtypeEquiv fun m => by rw [σ.isEntry_endMark]).symm
  simp only [degree, eulerChar, h]
  rfl

end DisorientedSurface

end ClarkMorrisonWalker

end
