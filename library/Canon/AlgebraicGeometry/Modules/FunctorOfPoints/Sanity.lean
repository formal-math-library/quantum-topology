import Canon.AlgebraicGeometry.Modules.FunctorOfPoints
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

universe v u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry.FunctorOfPoints.Sanity

variable {R : Type u} [CommRing R]

/-- `O(Spec B) = B`: the regular functions on the top open of `Spec B` form a ring isomorphic to
`B`, by evaluation at the identity (Yoneda). -/
theorem structurePresheaf_spec_top (B : CommAlgCat.{v} R) :
    Nonempty ((structurePresheaf (coyoneda.obj (op B))).obj (op ⊤) ≃+* B) :=
  ⟨(show ↥(regularFunctions (⊤ : Subfunctor (coyoneda.obj (op B)))) ≃+* B from
    { toFun := fun s => s.1 B ⟨𝟙 B, trivial⟩
      invFun := fun b => ⟨fun _ x => CommAlgCat.Hom.hom x.1 b, fun _ _ _ _ => rfl⟩
      left_inv := fun s => by
        apply Subtype.ext
        funext A x
        obtain ⟨x, hx⟩ := x
        calc CommAlgCat.Hom.hom x (s.1 B ⟨𝟙 B, trivial⟩) = s.1 A ⟨𝟙 B ≫ x, trivial⟩ :=
              (s.2 x ⟨𝟙 B, trivial⟩).symm
          _ = s.1 A ⟨x, hx⟩ := by rw [Category.id_comp]
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl })⟩

/-- `O(∅) = 0`: on an open all of whose points lie over zero rings (the empty open), the ring of
regular functions is the zero ring. -/
theorem subsingleton_structurePresheaf_obj {X : CommAlgCat.{v} R ⥤ Type v} (U : OpenSubfunctor X)
    (hU : ∀ (A : CommAlgCat.{v} R) (x : X.obj A), x ∈ U.1.obj A → Subsingleton A) :
    Subsingleton ((structurePresheaf X).obj (op U)) :=
  ⟨fun _ _ => Subtype.ext <| funext fun A => funext fun x =>
    @Subsingleton.elim _ (hU A x.1 x.2) _ _⟩

/-- Covers are tested on field points: the empty family covers an open `U` exactly when `U` has no
points with values in a field. -/
theorem bot_mem_zariskiCoverage_iff {X : CommAlgCat.{v} R ⥤ Type v} (U : OpenSubfunctor X) :
    (⊥ : Presieve U) ∈ (zariskiCoverage X).coverings U ↔
      ∀ F : CommAlgCat.{v} R, IsField F → U.1.obj F = ∅ := by
  constructor
  · intro h F hF
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨V, f, hf, -⟩ := h F hF x hx
    exact hf
  · intro h F hF x hx
    rw [h F hF] at hx
    exact hx.elim

/-- Every Goerss cover generates a covering sieve of the Zariski topology. -/
theorem generate_mem_zariskiTopology {X : CommAlgCat.{v} R ⥤ Type v} (U : OpenSubfunctor X)
    (S : Presieve U) (hS : S ∈ (zariskiCoverage X).coverings U) :
    Sieve.generate S ∈ zariskiTopology X U :=
  Coverage.Saturate.of U S hS

/-- Where `U ↦ Hom(U, 𝔾_a)` is already a sheaf (for instance on a scheme), the structure sheaf is
that presheaf: sheafification changes nothing. -/
theorem structureSheaf_iso_of_isSheaf (X : CommAlgCat.{v} R ⥤ Type v)
    (h : Presheaf.IsSheaf (zariskiTopology X) (structurePresheaf X)) :
    Nonempty ((structureSheaf X).obj ≅ structurePresheaf X) :=
  ⟨(sheafToPresheaf _ _).mapIso (sheafificationIso ⟨structurePresheaf X, h⟩).symm⟩

/-- Goerss's condition (2): restriction `F(U) → F(V)` is linear over the restriction
`O_X(U) → O_X(V)`. -/
theorem Modules.map_smul {X : CommAlgCat.{v} R ⥤ Type v} (M : Modules X) {U V : OpenSubfunctor X}
    (i : V ⟶ U) (r : (ringSheaf X).obj.obj (op U)) (m : M.val.obj (op U)) :
    M.val.map i.op (r • m) = (ringSheaf X).obj.map i.op r • M.val.map i.op m :=
  M.val.map_smul i.op r m

/-- The underlying presheaf of a sheaf of `O_X`-modules is a sheaf for the Zariski topology, not
only a presheaf. -/
theorem Modules.isSheaf' {X : CommAlgCat.{v} R ⥤ Type v} (M : Modules X) :
    Presheaf.IsSheaf (zariskiTopology X) M.val.presheaf :=
  M.isSheaf

/-- On an `R`-functor all of whose points lie over zero rings, the empty sieve covers every open. -/
private theorem bot_mem_zariskiTopology {X : CommAlgCat.{v} R ⥤ Type v}
    (hX : ∀ A : CommAlgCat.{v} R, X.obj A → Subsingleton A) (U : OpenSubfunctor X) :
    (⊥ : Sieve U) ∈ zariskiTopology X U := by
  rw [← Sieve.generate_bot]
  refine Coverage.Saturate.of U ⊥ fun F hF x _ => ?_
  exact absurd hF.nontrivial (not_nontrivial_iff_subsingleton.2 (hX F x))

/-- A covering sieve of `U` contains, for every point `x ∈ U(F)` with `F` a field, an open
`V ≤ U` with `x ∈ V(F)`: the Zariski topology is no finer than Goerss's covers on field points. -/
private theorem exists_of_mem_zariskiTopology {X : CommAlgCat.{v} R ⥤ Type v}
    {U : OpenSubfunctor X} {S : Sieve U} (hS : S ∈ zariskiTopology X U) (F : CommAlgCat.{v} R)
    (hF : IsField F) (x : X.obj F) (hx : x ∈ U.1.obj F) :
    ∃ (V : OpenSubfunctor X) (f : V ⟶ U), S f ∧ x ∈ V.1.obj F := by
  change Coverage.Saturate _ U S at hS
  induction hS with
  | of U T hT =>
    obtain ⟨V, f, hf, hxV⟩ := hT F hF x hx
    exact ⟨V, f, Sieve.le_generate T V f hf, hxV⟩
  | top U => exact ⟨U, 𝟙 U, trivial, hx⟩
  | transitive U S T _ _ ihS ihT =>
    obtain ⟨V, f, hf, hxV⟩ := ihS hx
    obtain ⟨W, g, hg, hxW⟩ := ihT hf hxV
    exact ⟨W, g ≫ f, hg, hxW⟩

/-- The degenerate case: on an `R`-functor all of whose points lie over zero rings (for instance
the empty functor on nonzero algebras), every sheaf of `O_X`-modules is zero, since the empty
family covers every open. -/
theorem Modules.isZero_of_forall_subsingleton {X : CommAlgCat.{v} R ⥤ Type v}
    (hX : ∀ A : CommAlgCat.{v} R, X.obj A → Subsingleton A) (M : Modules X) : IsZero M := by
  have h : ∀ U : OpenSubfunctor X, Subsingleton (M.val.obj (op U)) := fun U =>
    AddCommGrpCat.subsingleton_of_isZero
      (Sheaf.isTerminalOfBotCover ⟨M.val.presheaf, M.isSheaf⟩ U
        (bot_mem_zariskiTopology hX U)).isZero
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => ?_)))
  exact @Subsingleton.elim _ (h U.unop) _ _

/-- Non-degeneracy: if `X` has a point with values in a field, `O_X` as a module over itself is
not zero. Were it zero, `1 = 0` in `O_X(X)`, so `1 = 0` in `Hom(V, 𝔾_a)` on an open `V` of a
cover through the field point, which evaluates to `1 = 0` in the field. -/
theorem Modules.unit_not_isZero_of_isField {X : CommAlgCat.{v} R ⥤ Type v}
    (F : CommAlgCat.{v} R) (hF : IsField F) (x : X.obj F) :
    ¬ IsZero (SheafOfModules.unit (ringSheaf X)) := by
  intro h
  have h1 : IsZero ((SheafOfModules.unit (ringSheaf X)).val.obj (op ⊤)) :=
    Functor.map_isZero (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)) h
  have hs := ModuleCat.isZero_iff_subsingleton.1 h1
  have e : (toSheafify (zariskiTopology X) (structurePresheaf X)).app (op ⊤) 1 =
      (toSheafify (zariskiTopology X) (structurePresheaf X)).app (op ⊤) 0 :=
    @Subsingleton.elim _ hs _ _
  obtain ⟨V, f, hf, hxV⟩ := exists_of_mem_zariskiTopology
    (Presheaf.equalizerSieve_mem (zariskiTopology X) _ _ _ e) F hF x trivial
  have h10 : (1 : F) = 0 := congrArg (fun s => s.1 F ⟨x, hxV⟩) hf
  exact hF.nontrivial.exists_pair_ne.elim fun a ⟨b, hab⟩ =>
    hab (by rw [← mul_one a, ← mul_one b, h10, mul_zero, mul_zero])

/-- The structure sheaf `O_X`, as a module over itself, is quasi-coherent. -/
theorem isQuasicoherent_unit (X : CommAlgCat.{v} R ⥤ Type v) :
    (SheafOfModules.unit (ringSheaf X)).IsQuasicoherent := by
  have : (SheafOfModules.free (R := ringSheaf X) PUnit.{max u (v + 1) + 1}).IsQuasicoherent :=
    inferInstance
  exact (SheafOfModules.isQuasicoherent (ringSheaf X)).prop_of_iso
    (coproductUniqueIso fun _ : PUnit.{max u (v + 1) + 1} => SheafOfModules.unit (ringSheaf X)) this

/-- The zero sheaf is coherent: it is generated by the empty family, and the kernel of any
`O_U^(I) → 0` with `I` finite is `O_U^(I)`, of finite type. -/
theorem isCoherent_of_isZero {X : CommAlgCat.{v} R ⥤ Type v} {M : Modules X} (hM : IsZero M) :
    M.IsCoherent := by
  let σ : M.GeneratingSections := { I := PEmpty, s := fun i => i.elim, epi := hM.epi _ }
  let L : M.LocalGeneratorsData :=
    SheafOfModules.GeneratingSections.localGeneratorsData (J := zariskiTopology X) σ
  have hL : L.IsFiniteType := by
    constructor
    intro i
    constructor
    exact (inferInstance : Finite PEmpty.{max u (v + 1) + 1})
  refine ⟨?_, ?_⟩
  · constructor
    exact ⟨L, hL⟩
  intro U I _ f
  have hZ : IsZero (M.over U) :=
    Functor.map_isZero (SheafOfModules.pushforward (𝟙 ((ringSheaf X).over U))) hM
  obtain rfl : f = 0 := hZ.eq_of_tgt _ _
  let τ : (kernel (0 : SheafOfModules.free (R := (ringSheaf X).over U) I ⟶
      M.over U)).GeneratingSections :=
    (SheafOfModules.free.generatingSections (R := (ringSheaf X).over U) I).ofEpi
      (kernelZeroIsoSource (X := SheafOfModules.free (R := (ringSheaf X).over U) I)
        (Y := M.over U)).inv
  let L' : (kernel (0 : SheafOfModules.free (R := (ringSheaf X).over U) I ⟶
      M.over U)).LocalGeneratorsData :=
    SheafOfModules.GeneratingSections.localGeneratorsData (J := (zariskiTopology X).over U) τ
  have hL' : L'.IsFiniteType := by
    constructor
    intro i
    constructor
    exact (inferInstance : Finite I)
  constructor
  exact ⟨L', hL'⟩

/-- On an `R`-functor all of whose points lie over zero rings, every sheaf of `O_X`-modules is
coherent: it is zero, and the zero sheaf is coherent. -/
theorem isCoherent_of_forall_subsingleton {X : CommAlgCat.{v} R ⥤ Type v}
    (hX : ∀ A : CommAlgCat.{v} R, X.obj A → Subsingleton A) (M : Modules X) : M.IsCoherent :=
  isCoherent_of_isZero (Modules.isZero_of_forall_subsingleton hX M)

end AlgebraicGeometry.FunctorOfPoints.Sanity
