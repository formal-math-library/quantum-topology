import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Arrows
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.HigherCat.Adjoints
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjoints and Segal conditions in a larger universe

A diagram of a larger universe with small sets of simplices is a lifted diagram, and a small
diagram has adjoints, is an n-fold Segal space or is complete exactly when its lift is.

## Main results

* `CobordismLurie.AnyUniverse.exists_iso_comp_uliftFunctor`
* `CobordismLurie.AnyUniverse.admitsAdjoints_of_uliftFunctor`,
  `CobordismLurie.AnyUniverse.admitsAdjoints_uliftFunctor`
* `CobordismLurie.AnyUniverse.isNFoldSegal_uliftFunctor`
-/

universe u w v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

/-- A diagram of spaces with small sets of simplices is a lifted diagram. -/
theorem exists_iso_comp_uliftFunctor {C : Type w} [Category.{v} C] (W : C ⥤ SSet.{u})
    (hW : ∀ c m, Small.{0} ((W.obj c).obj m)) :
    ∃ Z : C ⥤ SSet.{0}, Nonempty (Z ⋙ SSet.uliftFunctor.{u} ≅ W) := by
  choose K e using fun c ↦ CobordismGeneral.Localisation.exists_iso_ulift (W.obj c) (hW c)
  let i := fun c ↦ (e c).some
  let Z : C ⥤ SSet.{0} :=
    { obj := K
      map := fun {c d} f ↦
        uliftFunctorFullyFaithful.{u}.preimage ((i c).hom ≫ W.map f ≫ (i d).inv)
      map_id := fun c ↦ uliftFunctorFullyFaithful.{u}.map_injective (by simp)
      map_comp := fun f g ↦ uliftFunctorFullyFaithful.{u}.map_injective (by simp) }
  exact ⟨Z, ⟨NatIso.ofComponents i fun f ↦ by simp [Z]⟩⟩

section Adjoints

variable (Y : SimplicialObject (SimplicialObject SSet.{0}))

/-- A bisimplicial space, lifted. -/
abbrev uliftBisimplicial : SimplicialObject (SimplicialObject SSet.{u}) :=
  Y ⋙ (SimplicialObject.whiskering _ _).obj SSet.uliftFunctor.{u}

/-- The lift reflects horizontal composition. -/
theorem isHorizontalComposite_of_ulift {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {a b c : HoArrow (Y _⦋1⦌)}
    (h : AdmitsAdjoints.IsHorizontalComposite (uliftBisimplicial.{u} Y) (ULift.up s) (ULift.up t)
      (uliftArrow a) (uliftArrow b) (uliftArrow c)) :
    AdmitsAdjoints.IsHorizontalComposite Y s t a b c := by
  obtain ⟨W, hs, ht, h₂, h₀, h₁⟩ := h
  obtain ⟨W, rfl⟩ := bijective_uliftArrow.{u}.2 W
  exact ⟨W, congrArg ULift.down hs, congrArg ULift.down ht,
    bijective_uliftArrow.{u}.1 ((uliftArrow_map _ _).trans h₂),
    bijective_uliftArrow.{u}.1 ((uliftArrow_map _ _).trans h₀),
    bijective_uliftArrow.{u}.1 ((uliftArrow_map _ _).trans h₁)⟩

/-- The lift reflects the simplices presenting adjunctions. -/
theorem isAdjunctionCell_of_ulift {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell (uliftBisimplicial.{u} Y) (ULift.up ω)) :
    AdmitsAdjoints.IsAdjunctionCell Y ω := by
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, hη, hε,
    hηr, hrε, hlη, hεl, ⟨z, hz, hzT⟩, ⟨z', hz', hzT'⟩⟩ := h
  obtain ⟨T, rfl⟩ := bijective_uliftArrow.{u}.2 T
  obtain ⟨T', rfl⟩ := bijective_uliftArrow.{u}.2 T'
  obtain ⟨η, rfl⟩ := bijective_uliftArrow.{u}.2 η
  obtain ⟨ε, rfl⟩ := bijective_uliftArrow.{u}.2 ε
  obtain ⟨η', rfl⟩ := bijective_uliftArrow.{u}.2 η'
  obtain ⟨ε', rfl⟩ := bijective_uliftArrow.{u}.2 ε'
  obtain ⟨lη, rfl⟩ := bijective_uliftArrow.{u}.2 lη
  obtain ⟨εl, rfl⟩ := bijective_uliftArrow.{u}.2 εl
  obtain ⟨ηr, rfl⟩ := bijective_uliftArrow.{u}.2 ηr
  obtain ⟨rε, rfl⟩ := bijective_uliftArrow.{u}.2 rε
  obtain ⟨z, rfl⟩ := bijective_uliftArrow.{u}.2 z
  obtain ⟨z', rfl⟩ := bijective_uliftArrow.{u}.2 z'
  refine ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, congrArg ULift.down hTs, congrArg ULift.down hTt,
    ?_, ?_, congrArg ULift.down hηs, congrArg ULift.down hηt, congrArg ULift.down hεs,
    congrArg ULift.down hεt, ?_, ?_, isHorizontalComposite_of_ulift.{u} Y ?_,
    isHorizontalComposite_of_ulift.{u} Y ?_, isHorizontalComposite_of_ulift.{u} Y ?_,
    isHorizontalComposite_of_ulift.{u} Y ?_,
    ⟨z, (isComposite_uliftArrow_iff _ _ _).1 hz, ?_⟩,
    ⟨z', (isComposite_uliftArrow_iff _ _ _).1 hz', ?_⟩⟩
  all_goals try refine (isComposite_uliftArrow_iff.{u} _ _ _).1 ?_
  all_goals simp only [uliftArrow_map, uliftArrow_id]
  all_goals assumption

/-- The lift reflects adjoint pairs. -/
theorem isAdjointPair_of_ulift {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair (uliftBisimplicial.{u} Y) (ULift.up l) (ULift.up r)) :
    AdmitsAdjoints.IsAdjointPair Y l r := by
  obtain ⟨⟨ω⟩, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  obtain ⟨e, rfl⟩ := bijective_uliftArrow.{u}.2 e
  obtain ⟨e', rfl⟩ := bijective_uliftArrow.{u}.2 e'
  exact ⟨ω, isAdjunctionCell_of_ulift Y hω,
    ⟨e, (isIso_uliftArrow_iff e).1 he, congrArg ULift.down hes, congrArg ULift.down het⟩,
    ⟨e', (isIso_uliftArrow_iff e').1 he', congrArg ULift.down hes', congrArg ULift.down het'⟩⟩

/-- The lift keeps horizontal composition. -/
theorem isHorizontalComposite_ulift {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {a b c : HoArrow (Y _⦋1⦌)} (h : AdmitsAdjoints.IsHorizontalComposite Y s t a b c) :
    AdmitsAdjoints.IsHorizontalComposite (uliftBisimplicial.{u} Y) (ULift.up s) (ULift.up t)
      (uliftArrow a) (uliftArrow b) (uliftArrow c) := by
  obtain ⟨W, hs, ht, h₂, h₀, h₁⟩ := h
  exact ⟨uliftArrow W, congrArg ULift.up hs, congrArg ULift.up ht,
    (uliftArrow_map _ _).symm.trans (congrArg uliftArrow h₂),
    (uliftArrow_map _ _).symm.trans (congrArg uliftArrow h₀),
    (uliftArrow_map _ _).symm.trans (congrArg uliftArrow h₁)⟩

/-- The lift keeps the simplices presenting adjunctions. -/
theorem isAdjunctionCell_ulift {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    AdmitsAdjoints.IsAdjunctionCell (uliftBisimplicial.{u} Y) (ULift.up ω) := by
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, hη, hε,
    hηr, hrε, hlη, hεl, ⟨z, hz, hzT⟩, ⟨z', hz', hzT'⟩⟩ := h
  refine ⟨uliftArrow T, uliftArrow T', uliftArrow η, uliftArrow ε, uliftArrow η', uliftArrow ε',
    uliftArrow lη, uliftArrow εl, uliftArrow ηr, uliftArrow rε,
    congrArg ULift.up hTs, congrArg ULift.up hTt, ?_, ?_, congrArg ULift.up hηs,
    congrArg ULift.up hηt, congrArg ULift.up hεs, congrArg ULift.up hεt, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨uliftArrow z, (isComposite_uliftArrow_iff _ _ _).2 hz, ?_⟩,
    ⟨uliftArrow z', (isComposite_uliftArrow_iff _ _ _).2 hz', ?_⟩⟩
  · have := (isComposite_uliftArrow_iff.{u} _ _ _).2 hT
    simp only [uliftArrow_id] at this
    exact this
  · have := (isComposite_uliftArrow_iff.{u} _ _ _).2 hT'
    simp only [uliftArrow_id] at this
    exact this
  · have := (isComposite_uliftArrow_iff.{u} _ _ _).2 hη
    simp only [uliftArrow_map] at this
    exact this
  · have := (isComposite_uliftArrow_iff.{u} _ _ _).2 hε
    simp only [uliftArrow_map] at this
    exact this
  · have := isHorizontalComposite_ulift.{u} Y hηr
    simp only [uliftArrow_id] at this
    exact this
  · have := isHorizontalComposite_ulift.{u} Y hrε
    simp only [uliftArrow_id] at this
    exact this
  · have := isHorizontalComposite_ulift.{u} Y hlη
    simp only [uliftArrow_id] at this
    exact this
  · have := isHorizontalComposite_ulift.{u} Y hεl
    simp only [uliftArrow_id] at this
    exact this
  · have := (isComposite_uliftArrow_iff.{u} _ _ _).2 hzT
    simp only [uliftArrow_map, uliftArrow_id] at this
    exact this
  · have := (isComposite_uliftArrow_iff.{u} _ _ _).2 hzT'
    simp only [uliftArrow_map, uliftArrow_id] at this
    exact this

/-- The lift keeps adjoint pairs. -/
theorem isAdjointPair_ulift {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair (uliftBisimplicial.{u} Y) (ULift.up l) (ULift.up r) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  exact ⟨ULift.up ω, isAdjunctionCell_ulift Y hω,
    ⟨uliftArrow e, (isIso_uliftArrow_iff e).2 he, congrArg ULift.up hes, congrArg ULift.up het⟩,
    ⟨uliftArrow e', (isIso_uliftArrow_iff e').2 he', congrArg ULift.up hes',
      congrArg ULift.up het'⟩⟩

variable {N : ℕ} {j : ℕ}

/-- Adjoints pass to isomorphic diagrams. -/
theorem admitsAdjoints_of_iso {X X' : NUpleSimplicialSpace.{u} N} (e : X ≅ X')
    (h : AdmitsAdjoints j X) : AdmitsAdjoints j X' := by
  let c : X.cells j ≅ X'.cells j :=
    Functor.curry.mapIso (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ e))
  intro f
  obtain ⟨⟨l, hl⟩, r, hr⟩ := h (((c.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
  have hf : ((c.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((c.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = f :=
    congrArg (fun t : X'.cells j ⟶ X'.cells j ↦
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) c.inv_hom_id
  refine ⟨⟨((c.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l, ?_⟩,
    ⟨((c.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r, ?_⟩⟩
  · have := exists_simplex_edges_map c.hom (fun _ hω ↦ UnitCounitCell.map c.hom hω) 1 2 2 3 _ _ hl
    rwa [hf] at this
  · have := exists_simplex_edges_map c.hom (fun _ hω ↦ UnitCounitCell.map c.hom hω) 1 2 2 3 _ _ hr
    rwa [hf] at this

/-- The lift to a larger universe reflects adjoints. -/
theorem admitsAdjoints_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (h : AdmitsAdjoints j (Z ⋙ SSet.uliftFunctor.{u})) : AdmitsAdjoints j Z := fun f ↦ by
  obtain ⟨⟨⟨l⟩, hl⟩, ⟨r⟩, hr⟩ := h (ULift.up f)
  exact ⟨⟨l, isAdjointPair_of_ulift.{u} _ hl⟩, ⟨r, isAdjointPair_of_ulift.{u} _ hr⟩⟩

/-- The lift to a larger universe keeps adjoints. -/
theorem admitsAdjoints_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (h : AdmitsAdjoints j Z) : AdmitsAdjoints j (Z ⋙ SSet.uliftFunctor.{u}) := by
  rintro ⟨f⟩
  obtain ⟨⟨l, hl⟩, r, hr⟩ := h f
  exact ⟨⟨ULift.up l, isAdjointPair_ulift.{u} _ hl⟩, ⟨ULift.up r, isAdjointPair_ulift.{u} _ hr⟩⟩

end Adjoints

variable {N : ℕ}

/-- The lift to a larger universe reflects the `n`-fold Segal condition. -/
theorem isNFoldSegal_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (h : IsNFoldSegal (Z ⋙ SSet.uliftFunctor.{u})) : IsNFoldSegal Z :=
  ⟨fun i k ↦ isSegalSpace_of_uliftFunctor (fun m ↦
      have : SSet.KanComplex (SSet.uliftFunctor.{u}.obj ((Z.slice i k) _⦋m⦌)) := (h.1 i k).1 m
      kanComplex_of_uliftFunctor.{u} _) (h.1 i k),
    fun i k l ↦ isWeakEquivalence_of_uliftFunctor_map.{u} (h.2 i k l)⟩

/-- The lift to a larger universe reflects completeness in a direction. -/
theorem satisfiesCSS_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N} {i : Fin N}
    (hZ : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (Z.obj (op S)))
    (h : SatisfiesCSS (Z ⋙ SSet.uliftFunctor.{u}) i) : SatisfiesCSS Z i :=
  fun k ↦ isCompleteSegalSpace_of_uliftFunctor (fun _ ↦ hZ _) (h k)

/-- The lift to a larger universe keeps the `n`-fold Segal condition. -/
theorem isNFoldSegal_uliftFunctor {Z : NUpleSimplicialSpace.{0} N} (h : IsNFoldSegal Z) :
    IsNFoldSegal (Z ⋙ SSet.uliftFunctor.{u}) :=
  ⟨fun i k ↦ isSegalSpace_uliftFunctor (h.1 i k),
    fun i k l ↦ CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (h.2 i k l)⟩

/-- The lift to a larger universe keeps completeness in a direction. -/
theorem satisfiesCSS_uliftFunctor {Z : NUpleSimplicialSpace.{0} N} {i : Fin N}
    (h : SatisfiesCSS Z i) : SatisfiesCSS (Z ⋙ SSet.uliftFunctor.{u}) i :=
  fun k ↦ isCompleteSegalSpace_uliftFunctor (h k)

/-- The lift to a larger universe keeps complete `n`-fold Segal spaces. -/
theorem isCompleteNFoldSegal_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (h : IsCompleteNFoldSegal Z) : IsCompleteNFoldSegal (Z ⋙ SSet.uliftFunctor.{u}) :=
  ⟨isNFoldSegal_uliftFunctor h.1,
    fun k ↦ have := h.2.1 k; CobordismGeneral.Localisation.kanComplex_ulift.{u} _,
    fun i ↦ satisfiesCSS_uliftFunctor (h.2.2 i)⟩

/-- The lift to a larger universe reflects complete `n`-fold Segal spaces. -/
theorem isCompleteNFoldSegal_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (h : IsCompleteNFoldSegal (Z ⋙ SSet.uliftFunctor.{u})) : IsCompleteNFoldSegal Z := by
  have hZ : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (Z.obj (op S)) := fun S ↦
    have : SSet.KanComplex (SSet.uliftFunctor.{u}.obj (Z.obj (op S))) := h.2.1 S
    kanComplex_of_uliftFunctor.{u} _
  exact ⟨isNFoldSegal_of_uliftFunctor h.1, hZ,
    fun i ↦ satisfiesCSS_of_uliftFunctor hZ (h.2.2 i)⟩

end CobordismLurie.AnyUniverse

end
