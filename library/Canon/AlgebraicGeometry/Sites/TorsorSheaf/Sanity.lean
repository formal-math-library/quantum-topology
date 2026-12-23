import Canon.AlgebraicGeometry.Sites.TorsorSheaf
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.Sheaf.Smooth

universe w' w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace PresheafOfGroups

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} {T : Cᵒᵖ ⥤ Type w}

/-- The right translation action of `G` on itself is trivialized over every object, by
the identity of `G|_U`. Fails if the trivialization is equivariant for left translation, or if
`RightAction.regular` is not right translation. Catalogue: nt-def-torsor-sheaf. -/
theorem RightAction.nonempty_trivialization_regular (U : C) :
    Nonempty ((RightAction.regular G).Trivialization U) :=
  ⟨{ iso := Iso.refl _, iso_act := fun _ _ _ => rfl }⟩

/-- Characterisation: a section `t ∈ T(U)` whose orbit maps `G(V) → T(V)`, `g ↦ t|_V g`, are
bijective for all `V → U` gives a trivialization of `T` over `U`. Fails if the trivialization is
equivariant for left rather than right translation. Catalogue: nt-def-torsor-sheaf. -/
theorem RightAction.nonempty_trivialization_of_bijective (a : RightAction G T) (U : C)
    (t : T.obj (op U))
    (h : ∀ V : Over U, Function.Bijective fun g : G.obj (op V.left) => a.act (T.map V.hom.op t) g) :
    Nonempty (a.Trivialization U) := by
  let o : ∀ V : (Over U)ᵒᵖ, G.obj (op V.unop.left) ≃ T.obj (op V.unop.left) :=
    fun V => Equiv.ofBijective _ (h V.unop)
  refine ⟨{ iso := (NatIso.ofComponents (fun V => (o V).toIso) ?_).symm, iso_act := ?_ }⟩
  · intro V W f
    ext g
    change a.act (T.map W.unop.hom.op t) (G.map f.unop.left.op g) =
      T.map f.unop.left.op (a.act (T.map V.unop.hom.op t) g)
    have ht : T.map f.unop.left.op (T.map V.unop.hom.op t) = T.map W.unop.hom.op t := by
      rw [← Functor.map_comp_apply, ← op_comp, Over.w f.unop]
    exact (congrArg (fun x => a.act x (G.map f.unop.left.op g)) ht).symm.trans
      (a.map_act f.unop.left.op _ g).symm
  · intro V s g
    change (o V).symm (a.act s g) = (o V).symm s * g
    apply (o V).injective
    rw [Equiv.apply_symm_apply]
    change _ = a.act (T.map V.unop.hom.op t) ((o V).symm s * g)
    rw [← a.act_mul]
    change _ = a.act ((o V) ((o V).symm s)) g
    rw [Equiv.apply_symm_apply]

/-- Characterisation: a trivialization over `U` makes `G(U)` act simply transitively on
`T(U)`. Fails if a trivialization is not required to be a bijection compatible with the action.
Catalogue: nt-def-torsor-sheaf. -/
theorem RightAction.Trivialization.existsUnique_act {a : RightAction G T} {U : C}
    (τ : a.Trivialization U) (t s : T.obj (op U)) : ∃! g : G.obj (op U), a.act t g = s := by
  let V : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let e : T.obj (op U) → G.obj (op U) := fun x => τ.iso.hom.app V x
  have he : Function.Injective e := (τ.iso.app V).toEquiv.injective
  have hact : ∀ g, e (a.act t g) = e t * g := fun g => τ.iso_act V t g
  refine ⟨(e t)⁻¹ * e s, he ?_, fun g hg => ?_⟩
  · rw [hact, mul_inv_cancel_left]
  · have hg : a.act t g = s := hg
    rw [← hg, hact, inv_mul_cancel_left]

/-- Characterisation: a trivializing covering makes the objects over which `T` is trivial cover
the final object, i.e. `T` satisfies the torsor condition. Fails if the covering only asks for
local sections instead of trivializations.
Catalogue: nt-def-trivializing-covering-for-a-torsor-sheaf. -/
theorem RightAction.IsTrivializingCovering.coversTop {a : RightAction G T}
    {J : GrothendieckTopology C} {I : Type w'} {Y : I → C} (h : a.IsTrivializingCovering J Y) :
    J.CoversTop fun U : {U : C // Nonempty (a.Trivialization U)} => U.1 := fun X =>
  J.superset_covering (by rintro Z f ⟨i, ⟨g⟩⟩; exact ⟨⟨Y i, h.2 i⟩, ⟨g⟩⟩) (h.1 X)

/-- Characterisation: on each member `Yᵢ` of a trivializing covering, `G(Yᵢ)` acts simply
transitively on `T(Yᵢ)`. Fails if the covering only asks for local sections `T(Yᵢ) ≠ ∅`.
Catalogue: nt-def-trivializing-covering-for-a-torsor-sheaf. -/
theorem RightAction.IsTrivializingCovering.existsUnique_act {a : RightAction G T}
    {J : GrothendieckTopology C} {I : Type w'} {Y : I → C} (h : a.IsTrivializingCovering J Y)
    (i : I) (t s : T.obj (op (Y i))) : ∃! g : G.obj (op (Y i)), a.act t g = s :=
  (h.2 i).elim fun τ => τ.existsUnique_act t s

/-- Degenerate case: the empty family is a trivializing covering iff the empty sieve covers every
object (e.g. the site of the empty scheme). Fails if the covering condition is dropped from the
predicate. Catalogue: nt-def-trivializing-covering-for-a-torsor-sheaf. -/
theorem RightAction.isTrivializingCovering_empty_iff (a : RightAction G T)
    (J : GrothendieckTopology C) (Y : PEmpty.{w' + 1} → C) :
    a.IsTrivializingCovering J Y ↔ ∀ X : C, (⊥ : Sieve X) ∈ J X :=
  ⟨fun h X => J.superset_covering (by rintro _ _ ⟨i, _⟩; exact i.elim) (h.1 X),
    fun h => ⟨fun X => J.superset_covering bot_le (h X), fun i => i.elim⟩⟩

end PresheafOfGroups

/-- The trivial torsor, `G` acting on itself by right translations, is a torsor sheaf:
it is trivial over every object. Fails if the trivialization is equivariant for left
translation, if `RightAction.regular` is not right translation, or if the torsor condition asks
for more than local triviality. Catalogue: nt-def-torsor-sheaf. -/
theorem Sheaf.RightTorsor.nonempty_regular {J : GrothendieckTopology C} (G : Sheaf J GrpCat.{w})
    (hG : Presheaf.IsSheaf J (G.obj ⋙ forget GrpCat)) : Nonempty (Sheaf.RightTorsor G) :=
  ⟨⟨⟨_, hG⟩, PresheafOfGroups.RightAction.regular G.obj, fun X =>
    J.superset_covering (fun Y _ _ => ⟨⟨Y, ⟨{ iso := Iso.refl _, iso_act := fun _ _ _ => rfl }⟩⟩,
      ⟨𝟙 Y⟩⟩) (J.top_mem X)⟩⟩

/-- Non-instance: a torsor sheaf whose sections are all empty exists only where the empty sieve
covers, so the empty sheaf is not a torsor on a site where some `⊥ ∉ J X`. Fails if local
triviality is replaced by the pseudo-torsor condition (simply transitive action), which the empty
sheaf satisfies vacuously. Catalogue: nt-def-torsor-sheaf. -/
theorem Sheaf.RightTorsor.bot_mem_of_isEmpty {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
    (P : Sheaf.RightTorsor G) (h : ∀ U : C, IsEmpty (P.obj.obj.obj (op U))) (X : C) : ⊥ ∈ J X :=
  J.superset_covering (by
    rintro Z f ⟨⟨U, ⟨τ⟩⟩, _⟩
    exact (h U).elim (τ.iso.inv.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)))) (P.coversTop X)

/-- Characterisation: for the trivial topology on a category with a final object `S`,
`G(S) → colim_𝒰 Ȟ⁰(𝒰, G)` over covering families (the class of the constant cochain on `{S}`) is
injective, as for any sheaf. Fails if every family (the empty one included) counts as a
covering: the empty covering collapses the colimit to a point. Catalogue: nt-def-nonabelian-h-1. -/
theorem GrothendieckTopology.cechH0_bot_ι_injective [HasTerminal C] (G : Cᵒᵖ ⥤ GrpCat.{w}) :
    Function.Injective fun x : G.obj (op (⊤_ C)) =>
      ((⊥ : GrothendieckTopology C).cechH0Diagram.{w'} G).ιColimitType
        (op (⊥ : GrothendieckTopology C).terminalCoveringFamily)
        ⟨fun _ => x, fun i j _ a b => by cases i; cases j; rw [terminal.hom_ext a b]⟩ := by
  have hc : ∀ 𝒰 : (⊥ : GrothendieckTopology C).CoveringFamily.{w'},
      ∃ i, Nonempty (⊤_ C ⟶ 𝒰.obj.obj i) := fun 𝒰 => by
    have h1 := GrothendieckTopology.bot_covering.1 (𝒰.property (⊤_ C))
    have h2 : (Sieve.ofObjects 𝒰.obj.obj (⊤_ C)).arrows (𝟙 _) := by rw [h1]; trivial
    exact h2
  choose i s using hc
  let c : Functor.CoconeTypes ((⊥ : GrothendieckTopology C).cechH0Diagram.{w'} G) :=
    ⟨G.obj (op (⊤_ C)), fun 𝒰 α => G.map (s 𝒰.unop).some.op (α.1 (i 𝒰.unop)),
      fun {𝒰 𝒱} φ => by
        funext α
        change G.map (s 𝒱.unop).some.op (G.map (φ.unop.hom.φ _).op (α.1 _)) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        exact α.2 _ _ _ _⟩
  intro x y hxy
  have := congrArg (((⊥ : GrothendieckTopology C).cechH0Diagram.{w'} G).descColimitType c) hxy
  simp only at this
  have key : ∀ (f : ⊤_ C ⟶ ⊤_ C) (z : G.obj (op (⊤_ C))), G.map f.op z = z := fun f z => by
    rw [terminal.hom_ext f (𝟙 _)]
    simp only [op_id, Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply]
  exact (key _ x).symm.trans (this.trans (key _ y))

/-- Degenerate case: if every `G(U)` is trivial and there is a final object, `Ȟ¹(G)` is the
point `{1}`. Fails if `Ȟ¹` forgets the identification along refinement data (one point per
covering). Catalogue: nt-def-nonabelian-h-1. -/
theorem GrothendieckTopology.cechH1_eq_one_of_subsingleton [HasTerminal C]
    (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w}) (hG : ∀ U, Subsingleton (G.obj U))
    (x : J.cechH1.{w'} G) : x = 1 := by
  obtain ⟨𝒰, y, rfl⟩ := Functor.ιColimitType_jointly_surjective _ x
  let φ : 𝒰.unop ⟶ J.terminalCoveringFamily :=
    ObjectProperty.homMk ⟨fun _ => PUnit.unit, fun _ => terminal.from _⟩
  have hsub : ∀ γ₁ γ₂ : PresheafOfGroups.OneCocycle G 𝒰.unop.obj.obj, γ₁ = γ₂ := by
    rintro ⟨⟨e₁, _⟩, _⟩ ⟨⟨e₂, _⟩, _⟩
    obtain rfl : e₁ = e₂ := by
      funext i j T a b; exact (hG _).elim _ _
    rfl
  have hall : ∀ y₁ y₂ : PresheafOfGroups.H1 G 𝒰.unop.obj.obj, y₁ = y₂ := by
    rintro ⟨γ₁⟩ ⟨γ₂⟩; exact congrArg (Quot.mk _) (hsub _ _)
  rw [hall y ((J.cechH1Diagram G).map φ.op (PresheafOfGroups.OneCocycle.class 1))]
  exact Functor.ιColimitType_map (J.cechH1Diagram G) φ.op (PresheafOfGroups.OneCocycle.class 1)

/-- Characterisation: the class of the trivial cocycle on any covering is the distinguished
point of `Ȟ¹(G)`. Fails if the refinement maps do not send trivial classes to trivial classes.
Catalogue: nt-def-nonabelian-h-1. -/
theorem GrothendieckTopology.cechH1_ι_one [HasTerminal C] (J : GrothendieckTopology C)
    (G : Cᵒᵖ ⥤ GrpCat.{w}) (𝒰 : J.CoveringFamily.{w'}) :
    (J.cechH1Diagram G).ιColimitType (op 𝒰) (PresheafOfGroups.OneCocycle.class 1) =
      (1 : J.cechH1.{w'} G) :=
  Functor.ιColimitType_map (J.cechH1Diagram G)
    (ObjectProperty.homMk ⟨fun _ => PUnit.unit, fun _ => terminal.from _⟩ :
      𝒰 ⟶ J.terminalCoveringFamily).op (PresheafOfGroups.OneCocycle.class 1)

/-- Characterisation: `Ȟ⁰(G)` is the value at the final object of Mathlib's plus construction
(Stacks 00W1) of `G` lifted to `GrpCat.{max u v w}`, as a group. Fails if `Ȟ⁰` is taken over
another diagram than the compatible families on covering sieves of the final object.
Catalogue: nt-def-nonabelian-h-1. -/
theorem GrothendieckTopology.nonempty_cechH0_iso_plusObj [HasTerminal C]
    (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w})
    [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ GrpCat.{max u v w}] :
    Nonempty (J.cechH0 G ≅ (J.plusObj (G ⋙ GrpCat.uliftFunctor.{max u v})).obj (op (⊤_ C))) :=
  ⟨(colimit.isoColimitCocone ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit _⟩).symm⟩

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]

/-- For the trivial torsor (a group object acting on itself), the functor-of-points
action is the product of points, `(t, g) ↦ t * g`. Fails if the action forgets `g`.
Catalogue: nt-def-torsor-sheaf. -/
theorem yonedaRightAction_regular_act (G : D) [GrpObj G] {U : D} (t g : U ⟶ G) :
    letI := RightActObj.regular G
    (yonedaRightAction G G).act (U := op U) t g = t * g :=
  (Hom.mul_def t g).symm

/-- Characterisation: the functor-of-points action at the universal point `(fst, snd)` of
`P × G` is the action morphism itself, so the action is recovered from the presheaf action.
Fails if the action forgets the `P`-object's action. Catalogue: nt-def-torsor-sheaf. -/
theorem yonedaRightAction_act_fst_snd (G P : D) [GrpObj G] [RightActObj G P] :
    (yonedaRightAction G P).act (U := op (P ⊗ G)) (fst P G) (snd P G) = RightActObj.act := by
  change lift (fst P G) (snd P G) ≫ _ = _
  rw [lift_fst_snd, Category.id_comp]

/-- Agreement (Poonen §6.5.6.2): the left `G`-action of the inverse torsor `T⁻¹`, as formalised
by `RightActObj.toModObjInv`, is the source's `g · t = t g⁻¹` on points. Fails if the inverse
torsor acts by `t g` (no inverse) or forgets the right action of `T`.
Catalogue: nt-con-inverse-torsor. -/
theorem toModObjInv_smul_eq_act_inv {G T : D} [GrpObj G] [RightActObj G T] {Z : D}
    (g : Z ⟶ G) (t : Z ⟶ T) :
    letI := RightActObj.toModObjInv (G := G) (T := T)
    g • t = lift t g⁻¹ ≫ RightActObj.act := by
  unfold RightActObj.toModObjInv
  simp [Hom.smul_def, comp_lift_assoc, GrpObj.comp_inv]

/-- Agreement (Poonen §6.5.6.2): the right `G`-action on `T⁻¹` built from a left action by
`ModObj.toRightActObjInv` is the source's `t · g = g⁻¹ t` on points.
Catalogue: nt-con-inverse-torsor. -/
theorem toRightActObjInv_act_eq_inv_smul {G T : D} [GrpObj G] [ModObj G T] {Z : D}
    (t : Z ⟶ T) (g : Z ⟶ G) :
    letI := ModObj.toRightActObjInv (G := G) (T := T)
    lift t g ≫ RightActObj.act = g⁻¹ • t := by
  unfold ModObj.toRightActObjInv
  simp [Hom.smul_def, comp_lift_assoc, GrpObj.comp_inv]

end CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Degenerate case: `H¹(S, 1) = {1}` for the trivial group scheme `1 = S`. Fails if the
notation is not `Ȟ¹` of the functor of points with its basepoint.
Catalogue: nt-not-abbreviated-notation-h-1-s-g-for-fppf-ech-cohomology. -/
theorem fppfH1_unit_eq_one (S : Scheme.{u}) [HasTerminal (Over S)]
    (x : S.fppfH1 (𝟙_ (Over S))) : x = 1 :=
  GrothendieckTopology.cechH1_eq_one_of_subsingleton _ _
    (fun _ => ⟨fun f g => toUnit_unique f g⟩) x

/-- Degenerate case: over the empty scheme, `H¹(∅, G) = {1}` for every group scheme `G`. Fails
if the coefficients are not the functor of points of `G` over `S`.
Catalogue: nt-not-abbreviated-notation-h-1-s-g-for-fppf-ech-cohomology. -/
theorem fppfH1_eq_one_of_isEmpty (S : Scheme.{u}) [IsEmpty S] [HasTerminal (Over S)] (G : Over S)
    [GrpObj G] (x : S.fppfH1 G) : x = 1 :=
  GrothendieckTopology.cechH1_eq_one_of_subsingleton _ _ (fun U => ⟨fun f g => by
    have : IsEmpty U.unop.left := ⟨fun p => isEmptyElim (U.unop.hom.base p)⟩
    exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩) x

/-- Characterisation: every class of `H¹(S, G)` is represented on a covering family whose
members are flat and locally of finite presentation over `S`. Fails if the site is the fpqc site
(its coverings need not be locally of finite presentation).
Catalogue: nt-not-abbreviated-notation-h-1-s-g-for-fppf-ech-cohomology. -/
theorem fppfH1_exists_flat_locallyOfFinitePresentation (S : Scheme.{u}) (G : Over S) [GrpObj G]
    (x : S.fppfH1 G) :
    ∃ 𝒰 : (fppfTopology.over S).CoveringFamily.{u},
      (∀ i, Flat (𝒰.obj.obj i).hom ∧ LocallyOfFinitePresentation (𝒰.obj.obj i).hom) ∧
      ∃ y, ((fppfTopology.over S).cechH1Diagram.{u} (yonedaGrpObj G)).ιColimitType (op 𝒰) y =
        x := by
  obtain ⟨𝒰, y, rfl⟩ := Functor.ιColimitType_jointly_surjective _ x
  have : fppfPrecoverage.HasIsos := ⟨fun f _ => f.singleton_mem_fppfPrecoverage⟩
  have hT : IsTerminal (Over.mk (𝟙 S)) := Over.mkIdTerminal
  obtain ⟨R, hR, hle⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1
    (((fppfTopology.over S).coversTop_iff_of_isTerminal _ hT _).1 𝒰.unop.property)
  choose Z f hf hs using (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hR.1
  have hP : ∀ s, Flat (f s) ∧ LocallyOfFinitePresentation (f s) := fun s => hR.2 (hf s)
  have hfac : ∀ s, ∃ i, Nonempty (Over.mk (f s ≫ 𝟙 S) ⟶ 𝒰.unop.obj.obj i) := fun s =>
    (Sieve.overEquiv_iff _ _).1 (hle _ _ (hf s))
  choose i φ using hfac
  let 𝒱 : (fppfTopology.over S).CoveringFamily.{u} :=
    ⟨⟨S, fun s => Over.mk (f s ≫ 𝟙 S)⟩, by
      rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ hT,
        GrothendieckTopology.mem_over_iff]
      refine GrothendieckTopology.superset_covering _ ?_
        (Precoverage.generate_mem_toGrothendieck (R := Presieve.ofArrows Z f)
          ((ofArrows_mem_precoverage_iff _).2 ⟨fun s => ⟨s, hs s⟩, fun s => hP s⟩))
      rintro W g ⟨V, h, k, ⟨s⟩, rfl⟩
      exact (Sieve.overEquiv_iff _ _).2
        ⟨s, ⟨Over.homMk h (Category.assoc _ _ _).symm⟩⟩⟩
  refine ⟨𝒱, fun s => ?_, ((fppfTopology.over S).cechH1Diagram (yonedaGrpObj G)).map
    (ObjectProperty.homMk ⟨i, fun s => (φ s).some⟩ : 𝒱 ⟶ 𝒰.unop).op y,
    Functor.ιColimitType_map _ _ _⟩
  simp only [𝒱, Over.mk_hom]
  exact hP s

end AlgebraicGeometry.Scheme

noncomputable section

namespace CategoryTheory.UnitsTorsor

open TopologicalSpace
open scoped Manifold ContDiff

/-- The sheaf `𝒪^×` of smooth maps `U → ℝˣ` on the open subsets `U ⊆ ℝ`, a sheaf of groups for
the open-cover topology (Mathlib's `smoothSheafGroup` for the Lie group `ℝˣ`). -/
def unitsSheaf : TopCat.Sheaf GrpCat.{0} (TopCat.of ℝ) :=
  smoothSheafGroup 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝˣ

/-- The underlying presheaf of sets of `𝒪^×` is a sheaf. -/
theorem unitsSheaf_isSheaf_forget :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of ℝ))
      (unitsSheaf.obj ⋙ forget GrpCat) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget GrpCat)).mp unitsSheaf.property

/-- The open interval `(0, 1) ⊆ ℝ`. -/
def unitInterval01 : Opens (TopCat.of ℝ) := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

/-- `𝒪^×(ℝ)` is not the trivial group: the constant function `-1` is not `1`. -/
theorem unitsSheaf_nontrivial :
    ∃ g : unitsSheaf.obj.obj (op (⊤ : Opens (TopCat.of ℝ))), g ≠ 1 := by
  refine ⟨⟨fun _ => -1, contMDiff_const⟩, fun h => ?_⟩
  have := congrArg (fun f : C^∞⟮𝓘(ℝ, ℝ), ↥(⊤ : Opens (TopCat.of ℝ)); 𝓘(ℝ, ℝ), ℝˣ⟯ =>
    ((f ⟨0, trivial⟩ : ℝˣ) : ℝ)) h
  change ((-1 : ℝˣ) : ℝ) = ((1 : ℝˣ) : ℝ) at this
  norm_num at this

end CategoryTheory.UnitsTorsor

end

noncomputable section

namespace CategoryTheory.UnitsTorsor

open TopologicalSpace

/-- The right action of `𝒪^×` on itself by right translations, `(t, g) ↦ t g` on smooth
nowhere-vanishing functions on each open `U ⊆ ℝ`. Catalogue: nt-def-torsor-sheaf. -/
def rightAction_prepWitness :
    PresheafOfGroups.RightAction unitsSheaf.obj (unitsSheaf.obj ⋙ forget GrpCat) :=
  PresheafOfGroups.RightAction.regular unitsSheaf.obj

/-- For a section `s ∈ G(U)`, left translation `t ↦ (s|_V)⁻¹ t` on `G|_U` commutes with right
translations, so it trivializes the trivial torsor over `U`. Catalogue: nt-def-torsor-sheaf. -/
def translateTrivialization {C : Type*} [Category C] (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C)
    (s : G.obj (op U)) : (PresheafOfGroups.RightAction.regular G).Trivialization U where
  iso := NatIso.ofComponents
    (fun V => (Equiv.mulLeft (G.map V.unop.hom.op s)⁻¹).toIso) fun {V W} f => by
      ext t
      change (G.map W.unop.hom.op s)⁻¹ *
          G.map f.unop.left.op (show G.obj (op V.unop.left) from t) =
        G.map f.unop.left.op
          ((G.map V.unop.hom.op s)⁻¹ * (show G.obj (op V.unop.left) from t))
      rw [map_mul, map_inv, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        Over.w f.unop]
  iso_act V t g :=
    (mul_assoc (G.map V.unop.hom.op s)⁻¹ (show G.obj (op V.unop.left) from t) g).symm

/-- The trivialization `t ↦ -t` of the trivial `𝒪^×`-torsor over `(0, 1)`: left translation by
the constant section `-1`, an equivariant isomorphism `T|_{(0,1)} ≅ 𝒪^×|_{(0,1)}` other than the
identity. Catalogue: nt-def-torsor-sheaf. -/
def trivialization_prepWitness : rightAction_prepWitness.Trivialization unitInterval01 :=
  translateTrivialization unitsSheaf.obj unitInterval01 ⟨fun _ => -1, contMDiff_const⟩

/-- The trivial `𝒪^×`-torsor sheaf on `ℝ`: `𝒪^×` acting on itself by right translations,
trivial over every open set. Catalogue: nt-def-torsor-sheaf. -/
def torsor_prepWitness : Sheaf.RightTorsor unitsSheaf where
  obj := ⟨_, unitsSheaf_isSheaf_forget⟩
  act := rightAction_prepWitness
  coversTop X := (Opens.grothendieckTopology (TopCat.of ℝ)).superset_covering
    (fun Y _ _ => ⟨⟨Y, ⟨{ iso := Iso.refl _, iso_act := fun _ _ _ => rfl }⟩⟩, ⟨𝟙 Y⟩⟩)
    ((Opens.grothendieckTopology (TopCat.of ℝ)).top_mem X)

/-- Non-degeneracy of the witnesses: some section of `𝒪^×` over `ℝ` moves the section `1` under
the witness action, so the group is not trivial and the action is not the trivial action.
Catalogue: nt-def-torsor-sheaf. -/
theorem rightAction_prepWitness_act_ne_self :
    ∃ g : unitsSheaf.obj.obj (op (⊤ : Opens (TopCat.of ℝ))),
      (show unitsSheaf.obj.obj (op ⊤) from
        rightAction_prepWitness.act (U := op ⊤) (1 : unitsSheaf.obj.obj (op ⊤)) g) ≠ 1 := by
  obtain ⟨g, hg⟩ := unitsSheaf_nontrivial
  refine ⟨g, ?_⟩
  change 1 * g ≠ 1
  rwa [_root_.one_mul]

end CategoryTheory.UnitsTorsor

end
