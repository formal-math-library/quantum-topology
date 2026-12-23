import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Sheaves.CommRingCat

universe u v w u'

open CategoryTheory Opposite Limits Topology

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- Every v-covering sieve of `Y` is jointly surjective on the points of `|Y|`. -/
theorem vTopology_jointlySurjective {Y : C} {S : Sieve Y} (hS : S ∈ P.vTopology Y) :
    ∀ y : P.space.obj Y, ∃ (Z : C) (f : Z ⟶ Y) (z : P.space.obj Z), S f ∧ P.space.map f z = y := by
  change P.vPrecoverage.Saturate Y S at hS
  induction hS with
  | of X R hR =>
    intro y
    rcases hR with ⟨-, hcov⟩ | ⟨W, f, rfl, -, -, hsurj⟩
    · obtain ⟨Z, f, hf, z, rfl⟩ := hcov y
      exact ⟨Z, f, z, Sieve.le_generate R Z f hf, rfl⟩
    · obtain ⟨w, rfl⟩ := hsurj y
      exact ⟨W, f, w, Sieve.le_generate _ W f Presieve.singleton.mk, rfl⟩
  | top X => exact fun y => ⟨X, 𝟙 X, y, trivial, by simp⟩
  | pullback X S _ Y g ih =>
    intro y
    obtain ⟨Z, f, z, hf, hz⟩ := ih (P.space.map g y)
    obtain ⟨W, w, a, b, hab, ha, -⟩ := P.exists_point g f y z hz.symm
    exact ⟨W, a, w, show S (a ≫ g) by rw [hab]; exact S.downward_closed hf b, ha⟩
  | transitive X S R _ _ ihS ihR =>
    intro y
    obtain ⟨Z, f, z, hf, rfl⟩ := ihS y
    obtain ⟨W, h, w, hh, rfl⟩ := ihR hf z
    exact ⟨W, h ≫ f, w, hh, by simp⟩

/-- The empty sieve does not v-cover a perfectoid space with a point. -/
theorem bot_not_mem_vTopology {Y : C} (y : P.space.obj Y) : (⊥ : Sieve Y) ∉ P.vTopology Y :=
  fun h => by
    obtain ⟨_, _, _, hf, -⟩ := P.vTopology_jointlySurjective h y
    exact hf

/-- A surjective map of affinoid perfectoid spaces is a v-cover (not an analytic-topology cover). -/
theorem generate_singleton_mem_vTopology {X Y : C} (f : X ⟶ Y) (hX : P.IsAffinoid X)
    (hY : P.IsAffinoid Y) (hf : Function.Surjective (P.space.map f)) :
    Sieve.generate (Presieve.singleton f) ∈ P.vTopology Y :=
  Precoverage.generate_mem_toGrothendieck (show _ ∨ _ from Or.inr ⟨X, f, rfl, hX, hY, hf⟩)

/-- The empty family v-covers a perfectoid space with empty underlying space. -/
theorem generate_bot_mem_vTopology {Y : C} [IsEmpty (P.space.obj Y)] :
    Sieve.generate (⊥ : Presieve Y) ∈ P.vTopology Y :=
  Precoverage.generate_mem_toGrothendieck
    (show _ ∨ _ from Or.inl ⟨fun _ _ h => False.elim h, fun y => isEmptyElim y⟩)

/-- A perfectoid space whose representable presheaf is a v-sheaf is a small v-sheaf. -/
theorem isSmallVSheaf_representable (X : C) (hX : Presheaf.IsSheaf P.vTopology (yoneda.obj X)) :
    P.IsSmallVSheaf ⟨yoneda.obj X, hX⟩ :=
  ⟨X, 𝟙 _, inferInstance⟩

/-- A v-sheaf receiving a v-surjection from a small v-sheaf is small. -/
theorem isSmallVSheaf_of_isLocallySurjective {G F : Sheaf P.vTopology (Type v)}
    (hG : P.IsSmallVSheaf G) (φ : G.obj ⟶ F.obj) [Presheaf.IsLocallySurjective P.vTopology φ] :
    P.IsSmallVSheaf F := by
  obtain ⟨X, f, hf⟩ := hG
  exact ⟨X, f ≫ φ, inferInstance⟩

/-- A v-sheaf with no sections over any perfectoid space is not small. -/
theorem not_isSmallVSheaf_of_isEmpty (F : Sheaf P.vTopology (Type v))
    (hF : ∀ T : C, IsEmpty (F.obj.obj (op T))) : ¬ P.IsSmallVSheaf F := by
  rintro ⟨X, f, -⟩
  exact (hF X).elim (f.app (op X) (𝟙 X))

/-- For the identity presentation of `h_X`, `|X| → |h_X|` is injective: `|h_X| = |X|`. -/
theorem underlyingSpace_representable_injective (X : C) :
    Function.Injective (Quot.mk (P.presentationRel (𝟙 (yoneda.obj X)))) := by
  intro x y h
  have h' := Quot.eq.1 h
  clear h
  induction h' with
  | rel x y hr =>
    obtain ⟨T, t, a, b, hab, rfl, rfl⟩ := hr
    obtain rfl : a = b := hab
    rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two maps `T → X` with the same composite to `F` send a point of `T` to the same point of
`|F|`. -/
theorem underlyingSpace_mk_eq {F : Cᵒᵖ ⥤ Type v} {X T : C} (f : yoneda.obj X ⟶ F)
    (g₁ g₂ : T ⟶ X) (h : f.app (op T) g₁ = f.app (op T) g₂) (t : P.space.obj T) :
    (Quot.mk _ (P.space.map g₁ t) : P.UnderlyingSpace f) = Quot.mk _ (P.space.map g₂ t) :=
  Quot.sound ⟨T, t, g₁, g₂, h, rfl, rfl⟩

/-- A spatial v-sheaf is small. -/
theorem IsSpatial.isSmallVSheaf {F : Cᵒᵖ ⥤ Type v} (h : P.IsSpatial F) :
    P.IsSmallVSheaf ⟨F, h.1⟩ := by
  obtain ⟨X, f, hf, -⟩ := h.2.2.2
  exact ⟨X, f, hf⟩

/-- The empty presheaf is quasicompact. -/
theorem isQuasiCompact_empty : P.IsQuasiCompact ((Functor.const Cᵒᵖ).obj PEmpty.{v + 1}) :=
  fun _ _ _ _ => ⟨∅, fun _ x => PEmpty.elim x⟩

/-- The whole v-sheaf is an open sub-v-sheaf of itself. -/
theorem isOpenSubfunctor_top (F : Cᵒᵖ ⥤ Type v) : P.IsOpenSubfunctor (⊤ : Subfunctor F) :=
  fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => by simp⟩

/-- The empty subpresheaf is not open when some section pulls back to a space with no points
(`G ×_F T` must contain the empty perfectoid space). -/
theorem not_isOpenSubfunctor_bot {F : Cᵒᵖ ⥤ Type v} {E T : C} (e : E ⟶ T)
    [IsEmpty (P.space.obj E)] (s : F.obj (op T)) : ¬ P.IsOpenSubfunctor (⊥ : Subfunctor F) := by
  intro h
  obtain ⟨U, -, hU⟩ := h T s
  simpa using (hU E e).2 (by rintro _ ⟨x, -⟩; exact isEmptyElim x)

/-- The presheaf with no sections is quasicompact and quasiseparated. -/
theorem isQuasiCompact_isQuasiSeparated_of_isEmpty (F : Cᵒᵖ ⥤ Type v)
    (hF : ∀ T : C, IsEmpty (F.obj (op T))) : P.IsQuasiCompact F ∧ P.IsQuasiSeparated F := by
  have qc : ∀ G : Cᵒᵖ ⥤ Type v, (∀ T : C, IsEmpty (G.obj (op T))) → P.IsQuasiCompact G :=
    fun G hG _ _ _ _ => ⟨∅, fun T x => (hG T).elim x⟩
  refine ⟨qc F hF, fun G H a b _ _ => qc _ fun T => ⟨fun x => (hF T).elim ?_⟩⟩
  exact (pullback.fst a b ≫ a).app (op T) x

/-- The one-point site: one object with a one-point space, affinoid, every map an open
immersion. -/
def pointData : PerfdData.{0, 0, 0} (Discrete PUnit.{1}) where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := by
    simpa using (IsOpenEmbedding.id : IsOpenEmbedding (id : PUnit → PUnit))
  compactSpace _ := by change CompactSpace PUnit; infer_instance
  exists_point {X _ _} _ _ x _ _ :=
    ⟨X, x, 𝟙 X, eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _, rfl, rfl⟩

/-- On the one-point site every v-covering sieve is the maximal sieve. -/
theorem pointData_eq_top {Y : Discrete PUnit.{1}} {S : Sieve Y}
    (hS : S ∈ pointData.vTopology Y) : S = ⊤ := by
  obtain ⟨Z, f, -, hf, -⟩ := pointData.vTopology_jointlySurjective hS PUnit.unit
  refine Sieve.id_mem_iff_eq_top.1 ?_
  have := S.downward_closed hf (eqToHom (Subsingleton.elim Y Z))
  rwa [Subsingleton.elim (eqToHom (Subsingleton.elim Y Z) ≫ f) (𝟙 Y)] at this

/-- On the one-point site every presheaf is a v-sheaf. -/
theorem pointData_isSheaf (F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) :
    Presheaf.IsSheaf pointData.vTopology F :=
  (isSheaf_iff_isSheaf_of_type _ _).2 fun _ _ hS => by
    rw [pointData_eq_top hS]
    exact Presieve.isSheafFor_top F

/-- On the one-point site a presheaf is quasicompact iff it has finitely many sections. -/
theorem pointData_isQuasiCompact_iff (F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) :
    pointData.IsQuasiCompact F ↔ Finite (F.obj (op ⟨⟨⟩⟩)) := by
  let e : ∀ T : Discrete PUnit.{1}, (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ T :=
    fun _ => eqToHom (Subsingleton.elim _ _)
  have hcov : ∀ {ι : Type} (X : ι → Discrete PUnit.{1}) (s : ∀ i, F.obj (op (X i))),
      pointData.JointlyCovers F X s ↔ ∀ x, ∃ i, F.map (e (X i)).op (s i) = x := by
    intro ι X s
    constructor
    · intro h x
      obtain ⟨W, g, -, ⟨V, a, b, ⟨i, h', hi⟩, -⟩, -⟩ :=
        pointData.vTopology_jointlySurjective (h ⟨⟨⟩⟩ x) PUnit.unit
      refine ⟨i, ?_⟩
      have := congrArg (F.map (e V).op) hi
      rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
        ← op_comp, Subsingleton.elim (e V ≫ h') (e (X i)), Subsingleton.elim (e V ≫ b) (𝟙 _),
        op_id, Functor.map_id_apply] at this
    · intro h T x
      obtain ⟨⟨⟩⟩ := T
      obtain ⟨i, hi⟩ := h x
      refine pointData.vTopology.superset_covering ?_ (pointData.vTopology.top_mem _)
      rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
      apply Sieve.le_generate
      exact ⟨i, e (X i), by rw [hi, op_id, Functor.map_id_apply]⟩
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h (F.obj (op ⟨⟨⟩⟩)) (fun _ => ⟨⟨⟩⟩) id ((hcov _ _).2 fun x =>
      ⟨x, by rw [Subsingleton.elim (e _) (𝟙 _), op_id, Functor.map_id_apply]; rfl⟩)
    choose g hg using (hcov _ _).1 ht
    have : Finite t := Finite.of_fintype _
    exact Finite.of_surjective (fun i : t => F.map (e ⟨⟨⟩⟩).op (id (i : F.obj (op ⟨⟨⟩⟩))))
      fun x => ⟨g x, hg x⟩
  · intro _ ι X s h
    choose g hg using (hcov X s).1 h
    have : Fintype (F.obj (op ⟨⟨⟩⟩)) := Fintype.ofFinite _
    classical
    exact ⟨Finset.univ.image g, (hcov _ _).2 fun x =>
      ⟨⟨g x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hg x⟩⟩

/-- On the one-point site a presheaf with exactly one section is spatial: it is qcqs, and `|F|`
is a point with basis `{|F|}`. -/
theorem pointData_isSpatial (F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) (x : F.obj (op ⟨⟨⟩⟩))
    (hF : ∀ y z : F.obj (op ⟨⟨⟩⟩), y = z) : pointData.IsSpatial F := by
  have hfin : ∀ G : (Discrete PUnit.{1})ᵒᵖ ⥤ Type, (∀ y z : G.obj (op ⟨⟨⟩⟩), y = z) →
      pointData.IsQuasiCompact G :=
    fun G hG => (pointData_isQuasiCompact_iff G).2 (@Finite.of_subsingleton _ ⟨hG⟩)
  let f : yoneda.obj (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ F := yonedaEquiv.symm x
  have : Subsingleton (pointData.UnderlyingSpace f) := ⟨fun a b => by
    induction a using Quot.ind; induction b using Quot.ind; rfl⟩
  refine ⟨pointData_isSheaf F, hfin F hF, fun G H a b hG hH => ?_, ⟨⟨⟩⟩, f,
    Presheaf.isLocallySurjective_of_surjective _ f fun U y =>
      ⟨eqToHom (Subsingleton.elim _ _), by obtain ⟨⟨⟨⟩⟩⟩ := U; exact hF _ _⟩,
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun u _ => Subsingleton.set_cases isOpen_empty isOpen_univ u)
      fun q u hq _ => ⟨Set.univ, ⟨⊤, isOpenSubfunctor_top _ _,
        hfin _ fun y z => Subtype.ext (hF _ _), ?_⟩,
        trivial, (Subsingleton.eq_univ_of_nonempty ⟨q, hq⟩).ge⟩⟩
  · rw [pointData_isQuasiCompact_iff] at hG hH ⊢
    exact Finite.of_equiv _ (pullbackObjIso a b _ ≪≫ Types.pullbackIsoPullback _ _).toEquiv.symm
  · refine (Set.eq_univ_of_forall fun q => ?_).symm
    induction q using Quot.ind
    exact ⟨PUnit.unit, ⟨⟨⟨⟩⟩, PUnit.unit, 𝟙 _, rfl, trivial⟩, rfl⟩

/-- Positive instance: on the one-point site, the representable presheaf of the point is
spatial. -/
theorem isSpatial_yoneda_pointData : pointData.IsSpatial (yoneda.obj ⟨⟨⟩⟩) :=
  pointData_isSpatial _ (𝟙 _) fun _ _ =>
    Subsingleton.elim (α := (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ ⟨⟨⟩⟩) _ _

/-- Non-instance through the quasicompactness clause: on the one-point site, the constant
presheaf `ℕ` (infinitely many sections) is not quasicompact, hence not spatial. -/
theorem not_isSpatial_const_nat : ¬ pointData.IsSpatial ((Functor.const _).obj ℕ) := fun h =>
  have : Finite ℕ := (pointData_isQuasiCompact_iff _).1 h.2.1
  not_finite ℕ

/-- Positive instance: on the one-point site, the representable presheaf of the point is locally
spatial, covered by itself. -/
theorem isLocallySpatial_yoneda_pointData : pointData.IsLocallySpatial (yoneda.obj ⟨⟨⟩⟩) := by
  refine ⟨pointData_isSheaf _, {⊤}, ?_, ?_⟩
  · rintro G rfl
    exact ⟨isOpenSubfunctor_top _ _, pointData_isSpatial _ ⟨𝟙 _, trivial⟩ fun _ _ =>
      Subtype.ext (Subsingleton.elim (α := (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ ⟨⟨⟩⟩) _ _)⟩
  · rw [sSup_singleton]
    exact top_le_iff.1 (Subfunctor.le_sheafify _ _)

/-- Non-degenerate inhabitant: the profinite v-site as `PerfdData`. `|S|` is the profinite set
`S`, `𝒪(S) = C(S, ℤ)` (continuous integer functions), every object is affinoid (quasicompact),
and the open immersions are the open embeddings. Points of `X`, `Y` over one point of `Z` lift
through the one-point space. Objects have arbitrary nonempty point spaces.
Catalogue: nt-def-v-topology. -/
def prof_prepWitness : PerfdData.{1, 0, 0} Profinite.{0} where
  space := Profinite.toTopCat
  ring := Profinite.toTopCat.op ⋙ TopCat.commRingYoneda.obj (TopCommRingCat.of ℤ)
  IsAffinoid _ := True
  openImmersion := fun _ _ f => IsOpenEmbedding f
  isOpenEmbedding _ hf := hf
  compactSpace {X} _ := (inferInstance : CompactSpace X)
  exists_point {X Y Z} f g x y h :=
    ⟨Profinite.of PUnit, PUnit.unit, CompHausLike.ofHom _ (ContinuousMap.const _ x),
      CompHausLike.ofHom _ (ContinuousMap.const _ y),
      by ext; exact h, rfl, rfl⟩

/-- In the profinite v-site, the two-point space is not covered by the empty sieve. -/
theorem prof_prepWitness_bot_not_mem :
    (⊥ : Sieve (Profinite.of (ULift (Fin 2)))) ∉
      prof_prepWitness.vTopology (Profinite.of (ULift (Fin 2))) :=
  bot_not_mem_vTopology prof_prepWitness (show ULift (Fin 2) from ⟨0⟩)

end AlgebraicGeometry.Perfectoid.PerfdData

namespace AlgebraicGeometry.Perfectoid.UntiltData

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v} A] (D : UntiltData C A)

/-- For a final pre-adic space `X` (the case `X = Spa ℤ_p`), `X^♦(S)` is the set of untilts of `S`:
`(Spa ℤ_p)^♦` is the untilt presheaf. -/
theorem diamond_fst_bijective {X : A} (hX : IsTerminal X) (S : Cᵒᵖ) :
    Function.Bijective (fun x : (D.diamond X).obj S => x.1) := by
  refine ⟨?_, fun u => ⟨⟨u, hX.from _⟩, rfl⟩⟩
  rintro ⟨u, φ⟩ ⟨u', φ'⟩ (rfl : u = u')
  rw [hX.hom_ext φ φ']

/-- If `S` has no untilts, `X^♦(S)` is empty for every `X`. -/
theorem diamond_isEmpty (X : A) (S : Cᵒᵖ) [IsEmpty (D.untilt.obj S)] :
    IsEmpty ((D.diamond X).obj S) :=
  ⟨fun x => isEmptyElim x.1⟩

/-- Test, abstract form of `(Spa 𝔽_p)^♦ = *`: if `X` receives a map from exactly one untilt of
`S`, and only one such map (over `𝔽_p`, only `S` itself maps to `Spa 𝔽_p`, uniquely), then
`X^♦(S)` is a point. -/
theorem diamond_obj_unique (X : A) (h : ∀ S : Cᵒᵖ, ∃! u : D.untilt.obj S,
      Nonempty (D.sharp.obj (op (D.untilt.elementsMk S u)) ⟶ X))
    (h' : ∀ (S : Cᵒᵖ) (u : D.untilt.obj S),
      Subsingleton (D.sharp.obj (op (D.untilt.elementsMk S u)) ⟶ X)) (S : Cᵒᵖ) :
    Nonempty (Unique ((D.diamond X).obj S)) := by
  obtain ⟨u, ⟨φ⟩, hu⟩ := h S
  refine ⟨⟨⟨⟨u, φ⟩⟩, ?_⟩⟩
  rintro ⟨u', φ'⟩
  obtain rfl := hu u' ⟨φ'⟩
  obtain rfl := (h' S u').elim φ' φ
  rfl

/-- Over the one-point category, any two untilts of the point are equal: untilts are taken up to
isomorphism. -/
theorem untilt_point_subsingleton : ∀ D : UntiltData (Discrete PUnit.{1}) (Discrete PUnit.{1}),
    Subsingleton (D.untilt.obj (op ⟨⟨⟩⟩)) := fun D =>
  ⟨fun s s' => D.eq_of_iso ⟨⟨⟩⟩ s s' (ObjectProperty.isoMk _ (Discrete.eqToIso rfl))
    (Subsingleton.elim _ _)⟩

/-- Over the one-point category, a perfectoid point is an untilt of the point: the point has an
untilt. -/
theorem untilt_point_nonempty : ∀ D : UntiltData (Discrete PUnit.{1}) (Discrete PUnit.{1}),
    D.IsPerfectoid ⟨⟨⟩⟩ → Nonempty (D.untilt.obj (op ⟨⟨⟩⟩)) := fun D h =>
  (D.exists_untilt ⟨⟨⟩⟩ ⟨⟨⟨⟩⟩, h⟩ (Discrete.eqToIso rfl)).elim fun s _ => ⟨s⟩

/-- With `A` a point, untilts lie over the one object `tilt(A)`: of two distinct points of a
discrete `C`, one has no untilt. -/
theorem untilt_bool_isEmpty : ∀ D : UntiltData (Discrete Bool) (Discrete PUnit.{1}),
    IsEmpty (D.untilt.obj (op ⟨true⟩)) ∨ IsEmpty (D.untilt.obj (op ⟨false⟩)) := by
  intro D
  by_contra h
  simp only [not_or, not_isEmpty_iff] at h
  obtain ⟨⟨s⟩, ⟨s'⟩⟩ := h
  have e := (D.tiltIso.app (op (D.untilt.elementsMk (op ⟨true⟩) s))).symm ≪≫
    D.tilt.mapIso (ObjectProperty.isoMk _ (Discrete.eqToIso rfl) :
      (D.IsPerfectoid.lift D.sharp D.sharp_mem).obj (op (D.untilt.elementsMk (op ⟨true⟩) s)) ≅
        (D.IsPerfectoid.lift D.sharp D.sharp_mem).obj
          (op (D.untilt.elementsMk (op ⟨false⟩) s'))) ≪≫
    D.tiltIso.app (op (D.untilt.elementsMk (op ⟨false⟩) s'))
  exact Bool.noConfusion (Discrete.eq_of_hom e.hom)

/-- All untilts lie over `Spa ℤ_p`: with `A` discrete, all untilts of the point are one object. -/
theorem sharp_point_eq : ∀ D : UntiltData (Discrete PUnit.{1}) (Discrete Bool),
    ∀ s s' : D.untilt.obj (op ⟨⟨⟩⟩), D.sharp.obj (op (D.untilt.elementsMk (op ⟨⟨⟩⟩) s)) =
      D.sharp.obj (op (D.untilt.elementsMk (op ⟨⟨⟩⟩) s')) := fun D s s' =>
  Discrete.ext ((Discrete.eq_of_hom (D.toSpaZp.app (op (D.untilt.elementsMk (op ⟨⟨⟩⟩) s)))).trans
    (Discrete.eq_of_hom (D.toSpaZp.app (op (D.untilt.elementsMk (op ⟨⟨⟩⟩) s')))).symm)

/-- Non-degenerate inhabitant: untilts in the profinite model over a base `B`, the two-point
space, in the role of `Spa ℤ_p`. `A` is the category of profinite sets over `B`, all perfectoid,
and the tilt forgets the map to `B`: the untilts of `S` are the maps `u : S → B`, with
`S♯ = (S, u)` and `(S♯)♭ = S`; `Spa ℤ_p` is `B` over itself.
Catalogue: nt-def-diamond-v-sheaf-associated-to-an-adic-space. -/
def untl_prepWitness :
    UntiltData.{1, 0, 1} Profinite.{0} (Over (Profinite.of (ULift (Fin 2)))) where
  untilt := yoneda.obj (Profinite.of (ULift (Fin 2)))
  sharp :=
    { obj x := Over.mk x.unop.2
      map {x y} f := Over.homMk f.unop.1.unop f.unop.2 }
  IsPerfectoid _ := True
  sharp_mem _ := trivial
  tilt := ObjectProperty.ι _ ⋙ Over.forget _
  tiltIso := Iso.refl _
  exists_untilt S T e :=
    ⟨e.inv ≫ T.obj.hom, ObjectProperty.isoMk _ (Over.isoMk e.symm), e.inv_hom_id⟩
  eq_of_iso S s s' φ h := by
    have h' : φ.hom.hom.left = 𝟙 _ := (Category.comp_id _).symm.trans h
    have hw : φ.hom.hom.left ≫ s' = s := Over.w φ.hom.hom
    rw [h', Category.id_comp] at hw
    exact hw.symm
  spaZp := Over.mk (𝟙 _)
  toSpaZp :=
    { app x := Over.homMk x.unop.2
      naturality x y f := Over.OverMorphism.ext (f.unop.2.trans (Category.comp_id _).symm) }

end AlgebraicGeometry.Perfectoid.UntiltData

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- For a v-locally surjective `f' : h_{X'} → F` and any `f : h_X → F`, every point of `X` has a
point of `X'` over it: both are images of one point of some `T` under maps with one composite to
`F`. -/
theorem exists_point_over {F : Cᵒᵖ ⥤ Type v} {X X' : C} (f : yoneda.obj X ⟶ F)
    (f' : yoneda.obj X' ⟶ F) (hf' : Presheaf.IsLocallySurjective P.vTopology f')
    {T : C} (a : T ⟶ X) (t : P.space.obj T) :
    ∃ (Z : C) (z : P.space.obj Z) (g : Z ⟶ X) (g' : Z ⟶ X'),
      f.app (op Z) g = f'.app (op Z) g' ∧ P.space.map g z = P.space.map a t ∧
      ∀ (b : T ⟶ X), f.app (op T) a = f.app (op T) b →
        ∃ g₂ : Z ⟶ X, f.app (op Z) g₂ = f'.app (op Z) g' ∧ P.space.map g₂ z = P.space.map b t := by
  obtain ⟨Z, g, z, ⟨c, hc⟩, hz⟩ := P.vTopology_jointlySurjective
    (Presheaf.imageSieve_mem P.vTopology f' (U := op T) (f.app (op T) a)) t
  have key : ∀ b : T ⟶ X, f.app (op T) a = f.app (op T) b →
      f.app (op Z) (g ≫ b) = f'.app (op Z) c :=
    fun b hb => (NatTrans.naturality_apply f g.op b).trans (by rw [← hb]; exact hc.symm)
  refine ⟨Z, z, g ≫ a, c, key a rfl, ?_, fun b hb => ⟨g ≫ b, key b hb, ?_⟩⟩
  · rw [Functor.map_comp, ConcreteCategory.comp_apply, hz]
  · rw [Functor.map_comp, ConcreteCategory.comp_apply, hz]

/-- Two points of `X'` over one point of `X` are related in `|X'| / |R'|`. -/
theorem presentationRel_of_over {F : Cᵒᵖ ⥤ Type v} {X X' : C} (f : yoneda.obj X ⟶ F)
    (f' : yoneda.obj X' ⟶ F) {T₁ T₂ : C} (t₁ : P.space.obj T₁) (t₂ : P.space.obj T₂)
    (g₁ : T₁ ⟶ X) (g₁' : T₁ ⟶ X') (g₂ : T₂ ⟶ X) (g₂' : T₂ ⟶ X')
    (h₁ : f.app (op T₁) g₁ = f'.app (op T₁) g₁') (h₂ : f.app (op T₂) g₂ = f'.app (op T₂) g₂')
    (h : P.space.map g₁ t₁ = P.space.map g₂ t₂) :
    P.presentationRel f' (P.space.map g₁' t₁) (P.space.map g₂' t₂) := by
  obtain ⟨W, w, a₁, a₂, ha, hw₁, hw₂⟩ := P.exists_point g₁ g₂ t₁ t₂ h
  refine ⟨W, w, a₁ ≫ g₁', a₂ ≫ g₂', ?_, ?_, ?_⟩
  · calc f'.app (op W) (a₁ ≫ g₁') = F.map a₁.op (f'.app (op T₁) g₁') :=
          NatTrans.naturality_apply f' a₁.op g₁'
      _ = F.map a₁.op (f.app (op T₁) g₁) := by rw [h₁]
      _ = f.app (op W) (a₁ ≫ g₁) := (NatTrans.naturality_apply f a₁.op g₁).symm
      _ = f.app (op W) (a₂ ≫ g₂) := by rw [ha]
      _ = F.map a₂.op (f.app (op T₂) g₂) := NatTrans.naturality_apply f a₂.op g₂
      _ = F.map a₂.op (f'.app (op T₂) g₂') := by rw [h₂]
      _ = f'.app (op W) (a₂ ≫ g₂') := (NatTrans.naturality_apply f' a₂.op g₂').symm
  · rw [Functor.map_comp, ConcreteCategory.comp_apply, hw₁]
  · rw [Functor.map_comp, ConcreteCategory.comp_apply, hw₂]

/-- For a v-locally surjective `f' : h_{X'} → F`, every point of `X` has a point of `X'` over it. -/
theorem exists_over {F : Cᵒᵖ ⥤ Type v} {X X' : C} (f : yoneda.obj X ⟶ F)
    (f' : yoneda.obj X' ⟶ F) (hf' : Presheaf.IsLocallySurjective P.vTopology f')
    (x : P.space.obj X) :
    ∃ x' : P.space.obj X', ∃ (Z : C) (z : P.space.obj Z) (g : Z ⟶ X) (g' : Z ⟶ X'),
      f.app (op Z) g = f'.app (op Z) g' ∧ P.space.map g z = x ∧ P.space.map g' z = x' := by
  obtain ⟨Z, z, g, g', e, hz, -⟩ := P.exists_point_over f f' hf' (𝟙 X) x
  exact ⟨_, Z, z, g, g', e, hz.trans (by rw [CategoryTheory.Functor.map_id]; rfl), rfl⟩

/-- Points of `X` related in `|X| / |R|` have related points of `X'` over them. -/
theorem mk_choose_exists_over_eq {F : Cᵒᵖ ⥤ Type v} {X X' : C} (f : yoneda.obj X ⟶ F)
    (f' : yoneda.obj X' ⟶ F) (hf' : Presheaf.IsLocallySurjective P.vTopology f')
    {x y : P.space.obj X} (h : P.presentationRel f x y) :
    (Quot.mk _ (P.exists_over f f' hf' x).choose : P.UnderlyingSpace f') =
      Quot.mk _ (P.exists_over f f' hf' y).choose := by
  obtain ⟨T, t, a, b, hab, rfl, rfl⟩ := h
  obtain ⟨Z, z, g, g', e, hz, hb⟩ := P.exists_point_over f f' hf' a t
  obtain ⟨g₂, e₂, hz₂⟩ := hb b hab
  obtain ⟨Z₁, z₁, g₁, g₁', e₁, p₁, q₁⟩ := (P.exists_over f f' hf' (P.space.map a t)).choose_spec
  obtain ⟨Z₃, z₃, g₃, g₃', e₃, p₃, q₃⟩ := (P.exists_over f f' hf' (P.space.map b t)).choose_spec
  rw [← q₁, ← q₃]
  exact (Quot.sound (P.presentationRel_of_over f f' z₁ z g₁ g₁' g g' e₁ e (p₁.trans hz.symm))).trans
    (Quot.sound (P.presentationRel_of_over f f' z₃ z g₃ g₃' g₂ g' e₃ e₂ (p₃.trans hz₂.symm))).symm

/-- Going to a point of `X'` over `x` and back to a point of `X` over it gives the class of `x`. -/
theorem mk_choose_exists_over_choose {F : Cᵒᵖ ⥤ Type v} {X X' : C} (f : yoneda.obj X ⟶ F)
    (f' : yoneda.obj X' ⟶ F) (hf : Presheaf.IsLocallySurjective P.vTopology f)
    (hf' : Presheaf.IsLocallySurjective P.vTopology f') (x : P.space.obj X) :
    (Quot.mk _ (P.exists_over f' f hf (P.exists_over f f' hf' x).choose).choose :
      P.UnderlyingSpace f) = Quot.mk _ x := by
  obtain ⟨Z₁, z₁, g₁, g₁', e₁, p₁, q₁⟩ := (P.exists_over f f' hf' x).choose_spec
  obtain ⟨Z₂, z₂, h, h', e₂, p₂, q₂⟩ :=
    (P.exists_over f' f hf (P.exists_over f f' hf' x).choose).choose_spec
  rw [← q₂, ← p₁]
  exact (Quot.sound (P.presentationRel_of_over f' f z₁ z₂ g₁' g₁ h h' e₁.symm e₂
    (q₁.trans p₂.symm))).symm

/-- Independence of the presentation, as sets: for v-locally surjective `f : h_X → F` and
`f' : h_{X'} → F`, the quotients `|X| / |R|` and `|X'| / |R'|` are in bijection, the class of a
point of `X` going to the class of any point of `X'` over it. Not claimed: a homeomorphism. The
statement asserts only some bijection; the map described is the proof's. -/
theorem underlyingSpace_equiv_of_isLocallySurjective {F : Cᵒᵖ ⥤ Type v} {X X' : C}
    (f : yoneda.obj X ⟶ F) (f' : yoneda.obj X' ⟶ F)
    (hf : Presheaf.IsLocallySurjective P.vTopology f)
    (hf' : Presheaf.IsLocallySurjective P.vTopology f') :
    Nonempty (P.UnderlyingSpace f ≃ P.UnderlyingSpace f') :=
  ⟨{ toFun := Quot.lift (fun x => Quot.mk _ (P.exists_over f f' hf' x).choose)
        fun _ _ h => P.mk_choose_exists_over_eq f f' hf' h
     invFun := Quot.lift (fun x => Quot.mk _ (P.exists_over f' f hf x).choose)
        fun _ _ h => P.mk_choose_exists_over_eq f' f hf h
     left_inv := fun q => Quot.inductionOn q fun x =>
        P.mk_choose_exists_over_choose f f' hf hf' x
     right_inv := fun q => Quot.inductionOn q fun x =>
        P.mk_choose_exists_over_choose f' f hf' hf x }⟩

end AlgebraicGeometry.Perfectoid.PerfdData
