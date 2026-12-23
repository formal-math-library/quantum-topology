import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Constant

/-!
# Sections of constant sheaves

An étale sheaf has no sections over the empty scheme. The value of a constant sheaf is a retract of
its sections over every object with a point.

## Main results

* `ComplementaryLemmas.AdicSheaves.exists_retract_constantSheaf`,
  `ComplementaryLemmas.AdicSheaves.exists_retract_constantSheaf_of_nonempty`
* `ComplementaryLemmas.AdicSheaves.isZero_sections_of_isEmpty`
-/

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComplementaryLemmas.AdicSheaves

/-- The value of a constant sheaf is a retract of its sections over every object with a point. -/
theorem exists_retract_constantSheaf {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Type w} [CommRing R] [HasWeakSheafify J (ModuleCat.{w} R)] (Φ : GrothendieckTopology.Point.{w} J) {T U : C}
    (hT : IsTerminal T) (u : Φ.fiber.obj U) (M : ModuleCat.{w} R) :
    ∃ (i : M ⟶ ((constantSheaf J (ModuleCat.{w} R)).obj M).obj.obj (op U)) (r : _ ⟶ M),
      i ≫ r = 𝟙 M := by
  let adj := constantSheafAdj J (ModuleCat.{w} R) hT
  let d : M ⟶ ((sheafSections J (ModuleCat.{w} R)).obj (op T)).obj (Φ.skyscraperSheaf M) :=
    Pi.lift fun _ : Φ.fiber.obj T => 𝟙 M
  let g := (adj.homEquiv M (Φ.skyscraperSheaf M)).symm d
  let π {V : C} (v : Φ.fiber.obj V) : (Φ.skyscraperSheaf M).obj.obj (op V) ⟶ M :=
    Pi.π (fun _ : Φ.fiber.obj V => M) v
  refine ⟨adj.unit.app M ≫ ((constantSheaf J _).obj M).obj.map (hT.from U).op,
    g.hom.app (op U) ≫ π u, ?_⟩
  have h : adj.unit.app M ≫ g.hom.app (op T) = d :=
    (adj.homEquiv_unit M (Φ.skyscraperSheaf M) g).symm.trans (Equiv.apply_symm_apply _ d)
  have h' := g.hom.naturality (hT.from U).op
  have hπ : (Φ.skyscraperSheaf M).obj.map (hT.from U).op ≫ π u = π (Φ.fiber.map (hT.from U) u) := by
    exact Pi.lift_π _ _
  rw [Category.assoc, reassoc_of% h', hπ, reassoc_of% h]
  exact Pi.lift_π _ _

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- An étale sheaf has no sections over the empty scheme. -/
theorem isZero_sections_of_isEmpty (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (U : X.Etale) [IsEmpty U.left] : IsZero (F.obj.obj (op U)) := by
  refine IsTerminal.isZero (F.isTerminalOfBotCover U ?_)
  convert! (Scheme.ofArrows_mem_smallEtaleTopology_iff (W := U) (ι := PEmpty.{1})
    (Z := fun i => i.elim) fun i => i.elim).2 (Subsingleton.elim _ _)
  ext Y f
  simp only [Sieve.bot_apply, false_iff]
  rintro ⟨_, _, _, ⟨i⟩, _⟩
  exact i.elim

/-- The value of a constant étale sheaf is a retract of its sections over every non-empty étale
scheme. -/
theorem exists_retract_constantSheaf_of_nonempty (U : X.Etale) [Nonempty U.left]
    (M : ModuleCat.{u} R) :
    ∃ (i : M ⟶ ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M).obj.obj (op U))
      (r : _ ⟶ M), i ≫ r = 𝟙 M := by
  obtain ⟨x⟩ := ‹Nonempty U.left›
  let s := (Scheme.SpecToEquivOfField (SeparableClosure (U.left.residueField x)) U.left).symm
    ⟨x, CommRingCat.ofHom (algebraMap (U.left.residueField x) _)⟩
  let s' : Spec (.of (SeparableClosure (U.left.residueField x))) ⟶ X := s ≫ U.hom
  exact exists_retract_constantSheaf (Scheme.pointSmallEtale s') terminalIsTerminal
    (Over.homMk s rfl : Over.mk s' ⟶ (Scheme.Etale.forget X).obj U) M

end ComplementaryLemmas.AdicSheaves
