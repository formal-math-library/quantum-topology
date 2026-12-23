import Canon.CobordismLurie.ComponentInclusion
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Tests for inclusions of path components

* The notion says: injective, with image the simplices all of whose vertices lie in some set of
  path components.
* It agrees with the component inclusions used to restrict weak equivalences.
* Into a Kan complex such an inclusion is injective on path components.
* A summand of a discrete space, the empty part, an isomorphism and the full simplicial subset on
  a union of path components are such inclusions.
* A vertex of an edge is none, as its component is larger; a fold of two points is none, as it is
  not injective.
-/

namespace CobordismLurie.ComponentInclusionSanity

open CategoryTheory Opposite Simplicial HigherCat

universe u

variable {A X : SSet.{u}} {f : A ⟶ X}

/-- It is the same notion as the component inclusions under which weak homotopy equivalences and
homotopy pullback squares restrict. -/
theorem iff_dualLink :
    IsPathComponentInclusion f ↔ CobordismLow.DualLink.IsComponentInclusion f :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.injective, h.mem_range⟩⟩

/-- The image is closed under path components. -/
theorem mem_range_of_π₀_eq (h : IsPathComponentInclusion f) {x y : X _⦋0⦌}
    (e : SSet.π₀.mk x = SSet.π₀.mk y) (hx : x ∈ Set.range (f.app (op ⦋0⦌))) :
    y ∈ Set.range (f.app (op ⦋0⦌)) :=
  ((iff_dualLink.1 h).mem_range_of_π₀_eq e).1 hx

/-- An inclusion of path components is exactly an injective map whose image consists of the
simplices with all vertices in some set of path components. -/
theorem iff_exists_components :
    IsPathComponentInclusion f ↔ Mono f ∧ ∃ S : Set (SSet.π₀ X), ∀ (l : ℕ) (s : X _⦋l⦌),
      s ∈ Set.range (f.app (op ⦋l⦌)) ↔ ∀ v : ⦋0⦌ ⟶ ⦋l⦌, SSet.π₀.mk (X.map v.op s) ∈ S := by
  constructor
  · intro h
    refine ⟨(iff_dualLink.1 h).mono,
      SSet.π₀.mk '' Set.range (f.app (op ⦋0⦌)), fun l s => ⟨?_, fun hs => ?_⟩⟩
    · rintro ⟨a, rfl⟩ v
      exact ⟨_, ⟨A.map v.op a, NatTrans.naturality_apply f v.op a⟩, rfl⟩
    · obtain ⟨x, hx, e⟩ := hs (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)
      exact h.2 s _ (mem_range_of_π₀_eq h e hx)
  · rintro ⟨hm, S, hS⟩
    refine ⟨fun l => (mono_iff_injective _).1 inferInstance, fun {l} s v hv => (hS l s).2 ?_⟩
    intro w
    have h0 := (hS 0 _).1 hv (𝟙 _)
    rw [op_id, X.map_id] at h0
    change SSet.π₀.mk (X.map v.op s) ∈ S at h0
    rw [SimplexCategory.eq_const_of_zero v] at h0
    rw [SimplexCategory.eq_const_of_zero w]
    exact π₀_mk_vertex_eq (n := ⦋l⦌) s (v.toOrderHom 0) (w.toOrderHom 0) ▸ h0

/-- Into a Kan complex it separates path components: it is injective on them, as an embedding
of spaces is. -/
theorem injective_mapπ₀ [SSet.KanComplex X] (h : IsPathComponentInclusion f) :
    Function.Injective (SSet.mapπ₀ f) := by
  intro a b e
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq X e
  obtain ⟨q, hq⟩ := h.2 p.edge (SimplexCategory.δ 1) ⟨x, p.src_eq.symm⟩
  exact SSet.π₀.sound (SSet.Edge.mk q
    (h.1 (op ⦋0⦌) ((NatTrans.naturality_apply f _ q).trans ((congrArg _ hq).trans p.src_eq)))
    (h.1 (op ⦋0⦌) ((NatTrans.naturality_apply f _ q).trans ((congrArg _ hq).trans p.tgt_eq))))

/-- An isomorphism includes all components. -/
theorem of_isIso (e : A ⟶ X) [IsIso e] : IsPathComponentInclusion e :=
  iff_dualLink.2 (CobordismLow.DualLink.IsComponentInclusion.of_isIso e)

/-- An injective function gives the inclusion of the discrete summand on its image. -/
theorem discrete_map {S T : Type u} {g : S → T} (hg : Function.Injective g) :
    IsPathComponentInclusion (discrete.map (↾g) : discrete.obj S ⟶ discrete.obj T) :=
  ⟨fun _ => hg, fun _ _ h => h⟩

/-- The empty part is a union of path components. -/
theorem of_isEmpty (hA : ∀ l, IsEmpty (A.obj l)) (g : A ⟶ X) : IsPathComponentInclusion g :=
  ⟨fun l a => (hA l).elim a, fun _ _ ⟨a, _⟩ => (hA _).elim a⟩

/-- The full simplicial subset on a union of components is such an inclusion. -/
theorem fullSubcomplex_ι (P : Set (X _⦋0⦌))
    (hP : ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ P → y ∈ P) :
    IsPathComponentInclusion (InfinityCat.fullSubcomplex X P).ι :=
  iff_dualLink.2 (CobordismLow.DualLink.isComponentInclusion_fullSubcomplex P hP)

/-- A vertex of an edge is no inclusion of path components. -/
theorem not_vertex_of_edge :
    ¬ IsPathComponentInclusion
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
  intro h
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  obtain ⟨a, ha⟩ := h.2 e (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext_zero_left _ _ rfl)⟩
  have := congrArg (fun s => (SSet.stdSimplex.objEquiv s) 1) ha
  exact (zero_ne_one : (0 : Fin 2) ≠ 1) this

/-- The fold of two points onto one is no inclusion of path components. -/
theorem not_fold :
    ¬ IsPathComponentInclusion (discrete.map (↾fun _ : ULift.{u} Bool => PUnit.unit) :
      discrete.obj (ULift.{u} Bool) ⟶ discrete.obj PUnit.{u + 1}) := fun h =>
  Bool.false_ne_true (congrArg ULift.down
    (h.1 (op ⦋0⦌) (a₁ := ⟨false⟩) (a₂ := ⟨true⟩) rfl))

end CobordismLurie.ComponentInclusionSanity
