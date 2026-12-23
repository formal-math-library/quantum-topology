import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Morphism
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Order
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Category.Profinite.Limits
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Separation.Profinite

universe u v w

open CategoryTheory Opposite Limits Topology

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- Every v-covering sieve of `Y` is jointly surjective on the points of `|Y|`. -/
theorem morphism_vTopology_jointlySurjective {Y : C} {S : Sieve Y} (hS : S ∈ P.vTopology Y) :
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

/-- A presheaf with finitely many sections in all is quasicompact. -/
theorem isQuasiCompact_of_finite (F : Cᵒᵖ ⥤ Type v) [Finite (Σ c : C, F.obj (op c))] :
    P.IsQuasiCompact F := by
  classical
  intro ι X s hs
  let σ : ι → Σ c : C, F.obj (op c) := fun i => ⟨X i, s i⟩
  choose g hg using fun z : Set.range σ => z.2
  have : Fintype (Set.range σ) := Fintype.ofFinite _
  refine ⟨Finset.univ.image g, fun T x => P.vTopology.superset_covering ?_ (hs T x)⟩
  refine Sieve.generate_mono ?_
  rintro T' k ⟨i, h, hi⟩
  have aux : ∀ a b : Σ c : C, F.obj (op c), a = b → ∀ h : T' ⟶ b.1,
      ∃ h' : T' ⟶ a.1, F.map h'.op a.2 = F.map h.op b.2 := by
    rintro a b rfl h
    exact ⟨h, rfl⟩
  obtain ⟨h', hh'⟩ := aux _ _ (hg ⟨σ i, i, rfl⟩) h
  exact ⟨⟨g ⟨σ i, i, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, h', hh'.trans hi⟩

/-- For an isomorphism `e : G ≅ F` and a presentation `x` of `F`, `|e|` is a homeomorphism from
`|G|` (presented by `x ≫ e⁻¹`) to `|F|`. -/
theorem exists_homeomorph_of_isIso {G F : Cᵒᵖ ⥤ Type v} (e : G ⟶ F) [IsIso e] {X : C}
    (x : yoneda.obj X ⟶ F) :
    ∃ φ : P.UnderlyingSpace (x ≫ inv e) ≃ₜ P.UnderlyingSpace x,
      P.IsUnderlyingMap e (x ≫ inv e) x φ := by
  have hinj : ∀ T, Function.Injective ((inv e).app T) := fun T =>
    (mono_iff_injective _).1 inferInstance
  have hr : ∀ p q, P.presentationRel (x ≫ inv e) p q ↔ P.presentationRel x p q := by
    intro p q
    constructor
    · rintro ⟨T, t, a, b, hab, rfl, rfl⟩
      exact ⟨T, t, a, b, hinj _ hab, rfl, rfl⟩
    · rintro ⟨T, t, a, b, hab, rfl, rfl⟩
      exact ⟨T, t, a, b, congrArg ((inv e).app _) hab, rfl, rfl⟩
  refine ⟨{ toFun := Quot.lift (Quot.mk _) fun p q h => Quot.sound ((hr p q).1 h)
            invFun := Quot.lift (Quot.mk _) fun p q h => Quot.sound ((hr p q).2 h)
            left_inv := by intro z; induction z using Quot.ind; rfl
            right_inv := by intro z; induction z using Quot.ind; rfl
            continuous_toFun := continuous_quot_lift _ continuous_quot_mk
            continuous_invFun := continuous_quot_lift _ continuous_quot_mk }, ?_⟩
  intro W w a b hab
  refine Quot.sound ⟨W, w, a, b, ?_, rfl, rfl⟩
  simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hab

/-- Characterisation, easiest instance: an isomorphism is universally closed (every base change
is an isomorphism, and `|·|` of an isomorphism is a homeomorphism). -/
theorem isUniversallyClosed_of_isIso {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) [IsIso f] :
    P.IsUniversallyClosed f := by
  intro F' g _ X x _
  obtain ⟨φ, hφ⟩ := P.exists_homeomorph_of_isIso (pullback.snd f g) x
  exact ⟨X, _, inferInstance, φ, hφ, φ.isClosedMap⟩

/-- The point of `Prop` underlying a point of `A ⊆ Prop`. -/
abbrev pt {A : Set Prop} (p : A) : Prop := p.1

/-- The open part `A ∩ {True}` of `A ⊆ Prop`, monotone in `A`. -/
abbrev sierpOpen : Set Prop ⥤ Set Prop :=
  Monotone.functor (f := fun A : Set Prop => A ∩ {True}) fun _ _ h =>
    Set.inter_subset_inter_left _ h

/-- `B ↦ ℤ^B`, with restriction of functions along inclusions. -/
def sierpFun : (Set Prop)ᵒᵖ ⥤ CommRingCat.{0} where
  obj B := CommRingCat.of (B.unop → ℤ)
  map h := CommRingCat.ofHom
    (RingHom.pi fun p => Pi.evalRingHom (fun _ => ℤ) (Set.inclusion (leOfHom h.unop) p))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Sierpiński site: subsets `A ⊆ Prop` ordered by inclusion, `|A| = A` with the Sierpiński
topology, maps the inclusions, every object affinoid, no open immersions,
`𝒪(A) = ℤ^{A ∩ {True}}` (functions on the open part), so that `B ⊆ A` is an isomorphism on rings
exactly when `A ∩ {True} ⊆ B`. -/
def sierp : PerfdData.{0, 0, 0} (Set Prop) where
  space :=
    { obj A := TopCat.of A
      map h := TopCat.ofHom ⟨Set.inclusion (leOfHom h), continuous_inclusion (leOfHom h)⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  ring := sierpOpen.op ⋙ sierpFun
  IsAffinoid _ := True
  openImmersion := fun _ _ _ => False
  isOpenEmbedding _ h := h.elim
  compactSpace {X} _ := by change CompactSpace X; infer_instance
  exists_point {X Y Z} f g x y h := by
    have hxy : pt (A := X) x = pt (A := Y) y := congrArg (pt (A := Z)) h
    refine ⟨{pt (A := X) x}, ⟨_, rfl⟩, homOfLE (Set.singleton_subset_iff.2 (x : X).2),
      homOfLE (Set.singleton_subset_iff.2 ?_), Subsingleton.elim _ _, rfl, Subtype.ext hxy⟩
    rw [hxy]
    exact (y : Y).2

/-- `|A|` for the identity presentation of `h_A` is `A` itself. -/
def quotHomeomorph (A : Set Prop) :
    sierp.UnderlyingSpace (𝟙 (yoneda.obj A)) ≃ₜ sierp.space.obj A where
  toFun := Quot.lift id (by rintro _ _ ⟨T, t, a, b, -, rfl, rfl⟩; rfl)
  invFun := Quot.mk _
  left_inv := by intro z; induction z using Quot.ind; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- The point of `Prop` underlying a point of `|F|` on the Sierpiński site. -/
def sierpVal {F : (Set Prop)ᵒᵖ ⥤ Type} {X : Set Prop} (x : yoneda.obj X ⟶ F) :
    sierp.UnderlyingSpace x → Prop :=
  Quot.lift (fun p => pt (A := X) p) (by rintro _ _ ⟨T, t, a, b, -, rfl, rfl⟩; rfl)

/-- On the Sierpiński site, `h_A(T)` is finite (at most one inclusion `T ⊆ A`). -/
local instance finite_yoneda_obj (A : Set Prop) (T : (Set Prop)ᵒᵖ) :
    Finite ((yoneda.obj A).obj T) :=
  inferInstanceAs (Finite (T.unop ⟶ A))

/-- Sections of a pullback of presheaves with finite sections are finite. -/
local instance finite_pullback_obj {F G H : (Set Prop)ᵒᵖ ⥤ Type} (a : F ⟶ H) (b : G ⟶ H)
    (T : (Set Prop)ᵒᵖ) [Finite (F.obj T)] [Finite (G.obj T)] : Finite ((pullback a b).obj T) :=
  Finite.of_equiv _ (pullbackObjIso a b T ≪≫ Types.pullbackIsoPullback _ _).toEquiv.symm

/-- On the Sierpiński site every map out of a presheaf with finite sections is quasicompact. -/
theorem sierp_isQuasiCompactMap {G F : (Set Prop)ᵒᵖ ⥤ Type} (f : G ⟶ F)
    [∀ T, Finite (G.obj T)] : sierp.IsQuasiCompactMap f :=
  fun _ _ _ => sierp.isQuasiCompact_of_finite _

/-- A presentation `h_Y ↠ F` covers every point of every `T` carrying a section of `F`. -/
theorem mem_of_isLocallySurjective {F : (Set Prop)ᵒᵖ ⥤ Type} {Y : Set Prop}
    (y : yoneda.obj Y ⟶ F) (hy : Presheaf.IsLocallySurjective sierp.vTopology y) {T : Set Prop}
    (s : F.obj (op T)) {p : Prop} (hp : p ∈ T) : p ∈ Y := by
  obtain ⟨Z, g, z, ⟨t, -⟩, hz⟩ := sierp.morphism_vTopology_jointlySurjective
    (Presheaf.imageSieve_mem sierp.vTopology y s) (⟨p, hp⟩ : T)
  have h1 : pt (A := Z) z = p := congrArg (pt (A := T)) hz
  have h2 : pt (A := Z) z ∈ Z := (z : Z).2
  rw [h1] at h2
  exact leOfHom (show Z ⟶ Y from t) h2

/-- In `Prop`, the complement of `{False}` is `{True}`. -/
theorem compl_false : ({False}ᶜ : Set Prop) = {True} := by
  ext q
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => eq_true (Classical.byContradiction fun hq => h (eq_false hq)),
    fun h h' => cast (h.symm.trans h') trivial⟩

/-- In the Sierpiński topology on `Prop`, the open point `{True}` is not closed. -/
theorem not_isClosed_true : ¬ IsClosed ({True} : Set Prop) := fun h => by
  have h1 : ({True}ᶜ : Set Prop) ∈ 𝓝 False :=
    h.isOpen_compl.mem_nhds (Set.mem_compl fun h' => cast (Set.mem_singleton_iff.1 h').symm trivial)
  rw [nhds_false, Filter.mem_top] at h1
  exact (Set.eq_univ_iff_forall.1 h1 True) (Set.mem_singleton True)

/-- `|h_{False}| → |h_Prop|` is a closed embedding. -/
theorem isClosedEmbedding_false :
    IsClosedEmbedding (sierp.space.map (homOfLE (Set.subset_univ ({False} : Set Prop)))) := by
  show IsClosedEmbedding (Set.inclusion (Set.subset_univ ({False} : Set Prop)))
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [Set.range_inclusion]
  have hc : IsClosed ({False} : Set Prop) := isOpen_compl_iff.1 (by
    rw [compl_false]
    exact isOpen_singleton_true)
  exact IsClosed.preimage continuous_subtype_val hc

/-- A map `|G| → |F|` compatible with `f`, where `|G|` is the open point of `|F| = Prop`, has a
non-closed image. -/
theorem not_isClosed_range_sierp {G F : (Set Prop)ᵒᵖ ⥤ Type} (f : G ⟶ F)
    (hF : ∀ (T : (Set Prop)ᵒᵖ) (s t : F.obj T), s = t) {Y X : Set Prop} (hY : Y ⊆ {True})
    (hTY : True ∈ Y) (hX : ∀ p, p ∈ X) (y : yoneda.obj Y ⟶ G) (x : yoneda.obj X ⟶ F)
    (φ : sierp.UnderlyingSpace y → sierp.UnderlyingSpace x) (hφ : sierp.IsUnderlyingMap f y x φ) :
    ¬ IsClosed (Set.range φ) := by
  intro hc
  let ι : Prop → sierp.UnderlyingSpace x := fun q => Quot.mk _ (⟨q, hX q⟩ : X)
  have hι : Continuous ι := continuous_quot_mk.comp (continuous_id.subtype_mk _)
  have hcompat : ∀ p : sierp.space.obj Y, φ (Quot.mk _ p) = ι (pt (A := Y) p) :=
    fun p => hφ Y p (𝟙 Y) (homOfLE fun q _ => hX q) (hF _ _ _)
  have key : ι ⁻¹' Set.range φ = {True} := by
    ext q
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨p, rfl⟩ := Quot.exists_rep z
      rw [hcompat] at hz
      have h2 : pt (A := Y) p = q := congrArg (sierpVal x) hz
      rw [← h2]
      exact hY (p : Y).2
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨Quot.mk _ (⟨True, hTY⟩ : Y), hcompat _⟩
  have := IsClosed.preimage hι hc
  rw [key] at this
  exact not_isClosed_true this

/-- The presheaf `h_Prop` (one section over every `A`) is a v-sheaf. -/
theorem isSheaf_yoneda_univ : Presheaf.IsSheaf sierp.vTopology (yoneda.obj (Set.univ : Set Prop)) :=
  (isSheaf_iff_isSheaf_of_type _ _).2 fun T _ _ _ _ =>
    ⟨homOfLE (Set.subset_univ T), fun Y _ _ => Subsingleton.elim (α := Y ⟶ Set.univ) _ _,
      fun _ _ => Subsingleton.elim (α := T ⟶ Set.univ) _ _⟩

/-- On the Sierpiński site every map of representables is a monomorphism (the site is thin). -/
local instance mono_yoneda_map {A B : Set Prop} (h : A ⟶ B) : Mono (yoneda.map h) := by
  have : ∀ T, Mono ((yoneda.map h).app T) := fun T =>
    (mono_iff_injective _).2 fun a b _ => Subsingleton.elim (α := T.unop ⟶ A) a b
  exact NatTrans.mono_of_mono_app _

/-- On the Sierpiński site, `B ⊆ A` is an isomorphism on rings when `A ∩ {True} ⊆ B`. -/
theorem sierp_isIso_ring {A B : Set Prop} (g : B ⟶ A) (h : A ∩ {True} ⊆ B) :
    IsIso (sierp.ring.map g.op) := by
  have : IsIso (sierpOpen.map g) :=
    ⟨homOfLE fun p hp => ⟨h hp, hp.2⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsIso (sierpFun.map (sierpOpen.map g).op))

/-- On the Sierpiński site, `B ⊆ A` is an isomorphism on rings only when `A ∩ {True} ⊆ B`. -/
theorem sierp_subset_of_isIso_ring {A B : Set Prop} (g : B ⟶ A)
    [IsIso (sierp.ring.map g.op)] : A ∩ {True} ⊆ B := by
  rintro p ⟨hpA, hp⟩
  rw [Set.mem_singleton_iff] at hp
  subst hp
  by_contra hB
  have h0 : (0 : sierp.ring.obj (op B)) = 1 :=
    funext fun q => absurd ((Set.mem_singleton_iff.1 q.2.2) ▸ q.2.1) hB
  have h1 := congrArg (inv (sierp.ring.map g.op)).hom h0
  rw [map_zero, map_one] at h1
  exact zero_ne_one (congrFun h1 ⟨True, hpA, rfl⟩)

/-- The `Spa(R, R°) ⊆ Spa(R, R⁺)` of the Sierpiński site: the open (rank-one) point `True`. -/
def sierpLocus : sierp.PowerBoundedLocus where
  obj A := A ∩ {True}
  ι _ := homOfLE Set.inter_subset_left
  isAffinoid _ := trivial
  isIso_ring _ := sierp_isIso_ring _ fun _ hp => hp
  isEmbedding _ := IsEmbedding.inclusion Set.inter_subset_left
  minimal g _ _ hg := by
    have := hg
    exact ⟨homOfLE (sierp_subset_of_isIso_ring g), Subsingleton.elim _ _⟩

/-- Every power-bounded locus of the Sierpiński site has `X° = X ∩ {True}`: minimality and the
isomorphism on rings pin it down, so any two lawful loci have the same `obj`. -/
theorem powerBoundedLocus_obj_eq (L : sierp.PowerBoundedLocus) (A : Set Prop) :
    L.obj A = A ∩ {True} := by
  have := L.isIso_ring A
  obtain ⟨h, -⟩ := L.minimal (homOfLE (Set.inter_subset_left : A ∩ {True} ⊆ A)) trivial trivial
    (sierp_isIso_ring _ fun _ hp => hp)
  exact Set.Subset.antisymm (leOfHom h) (sierp_subset_of_isIso_ring (L.ι A))

/-- Non-instance: the identity family `X° = X` (under which partial properness would be mere
quasiseparatedness) is not a power-bounded locus of the Sierpiński site. -/
theorem not_exists_powerBoundedLocus_id : ¬ ∃ L : sierp.PowerBoundedLocus, ∀ A, L.obj A = A := by
  rintro ⟨L, hL⟩
  have h : (Set.univ : Set Prop) = Set.univ ∩ {True} :=
    (hL Set.univ).symm.trans (powerBoundedLocus_obj_eq L Set.univ)
  have : False ∈ (Set.univ : Set Prop) ∩ {True} := h ▸ Set.mem_univ False
  exact cast (Set.mem_singleton_iff.1 this.2).symm trivial

/-- Positive instance: the closed point `h_{False} → h_Prop` is a closed immersion. -/
theorem isClosedImmersion_false :
    sierp.IsClosedImmersion (yoneda.map (homOfLE (Set.subset_univ ({False} : Set Prop)))) :=
  ⟨sierp_isQuasiCompactMap _, fun T a b _ => Subsingleton.elim (α := T.unop ⟶ {False}) a b,
    {False}, 𝟙 _, Set.univ, 𝟙 _, inferInstance, inferInstance,
    (quotHomeomorph Set.univ).symm ∘ sierp.space.map (homOfLE (Set.subset_univ _)) ∘
      quotHomeomorph {False}, fun _ _ _ _ _ => rfl,
    (quotHomeomorph _).symm.isClosedEmbedding.comp
      (isClosedEmbedding_false.comp (quotHomeomorph _).isClosedEmbedding)⟩

/-- Non-instance: the open point `h_{True} → h_Prop` (quasicompact, injective, and a
homeomorphism onto `{True}`) is not a closed immersion: `{True}` is not closed. -/
theorem not_isClosedImmersion_true :
    ¬ sierp.IsClosedImmersion (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) := by
  rintro ⟨-, -, Y, y, X, x, hy, hx, φ, hφ, hcl⟩
  exact not_isClosed_range_sierp _ (fun T _ _ => Subsingleton.elim (α := T.unop ⟶ Set.univ) _ _)
    (leOfHom (show Y ⟶ ({True} : Set Prop) from y.app (op Y) (𝟙 Y)))
    (mem_of_isLocallySurjective y hy (T := {True}) (𝟙 _) (Set.mem_singleton _))
    (fun p => mem_of_isLocallySurjective x hx (T := Set.univ) (𝟙 _) (Set.mem_univ p))
    y x φ hφ hcl.isClosed_range

/-- On the Sierpiński site a monomorphism out of a representable is separated (its diagonal is
an isomorphism). -/
theorem isSeparated_of_mono {A : Set Prop} {F : (Set Prop)ᵒᵖ ⥤ Type} (f : yoneda.obj A ⟶ F)
    [Mono f] : sierp.IsSeparated f := by
  obtain ⟨φ, hφ⟩ := sierp.exists_homeomorph_of_isIso (pullback.diagonal f) (pullback.diagonal f)
  exact ⟨sierp_isQuasiCompactMap _, fun T a b _ => Subsingleton.elim (α := T.unop ⟶ A) a b,
    A, _, A, _, inferInstance, inferInstance, φ, hφ, φ.isClosedEmbedding⟩

/-- Positive instance separating `IsSeparated` from `IsClosedImmersion`: the open point
`h_{True} → h_Prop` is separated, though it is not a closed immersion. -/
theorem isSeparated_true :
    sierp.IsSeparated (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) ∧
      ¬ sierp.IsClosedImmersion (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) :=
  ⟨isSeparated_of_mono _, not_isClosedImmersion_true⟩

/-- Degenerate instance: the identity of `h_A` is proper. -/
theorem isProper_id (A : Set Prop) : sierp.IsProper (𝟙 (yoneda.obj A)) :=
  ⟨sierp_isQuasiCompactMap _, isSeparated_of_mono _, sierp.isUniversallyClosed_of_isIso _⟩

/-- Degenerate instance, all parameters fixed: the identity of `h_Prop` on the Sierpiński site
is proper. -/
theorem isProper_id_univ : sierp.IsProper (𝟙 (yoneda.obj (Set.univ : Set Prop))) :=
  isProper_id _

/-- Non-instance: the open point `h_{True} → h_Prop` is quasicompact and separated but not
proper: `|h_{True}| → |h_Prop|` is not a closed map. -/
theorem not_isProper_true :
    ¬ sierp.IsProper (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) := by
  intro hp
  obtain ⟨Y, y, hy, φ, hφ, hcl⟩ := hp.universallyClosed (yoneda.obj Set.univ) (𝟙 _)
    isSheaf_yoneda_univ Set.univ (𝟙 _) inferInstance
  refine not_isClosed_range_sierp _ (fun T _ _ => Subsingleton.elim (α := T.unop ⟶ Set.univ) _ _)
    (leOfHom (show Y ⟶ ({True} : Set Prop) from (y ≫ pullback.fst _ _).app (op Y) (𝟙 Y)))
    (mem_of_isLocallySurjective y hy
      ((pullback.lift (𝟙 _) (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop))))
        (by simp)).app (op {True}) (𝟙 _)) (Set.mem_singleton _))
    (fun p => Set.mem_univ p) y (𝟙 _) φ hφ ?_
  rw [← Set.image_univ]
  exact hcl _ isClosed_univ

/-- Positive instance: the closed point `h_{False} → h_Prop` is partially proper (a test object
`A` whose open part `A ∩ {True}` maps to `{False}` has no point `True`, so lies in `{False}`;
hence every square met has `X° = ∅`, and the pair `{True} ⊂ Prop` is never tested). Degenerate.
-/
theorem isPartiallyProper_false :
    sierpLocus.IsPartiallyProper (yoneda.map (homOfLE (Set.subset_univ ({False} : Set Prop)))) := by
  refine ⟨sierp_isQuasiCompactMap _, fun A _ a b _ => ?_⟩
  have ha : A ∩ {True} ⊆ {False} := leOfHom (show A ∩ {True} ⟶ ({False} : Set Prop) from a)
  have hA : A ⊆ {False} := fun p hp => by
    by_cases hp' : p
    · have hT : p = True := eq_true hp'
      subst hT
      exact absurd (Set.mem_singleton_iff.1 (ha ⟨hp, rfl⟩)) fun h => cast h trivial
    · exact eq_false hp'
  exact ⟨homOfLE hA, ⟨Subsingleton.elim (α := A ∩ {True} ⟶ ({False} : Set Prop)) _ _,
    Subsingleton.elim (α := A ⟶ (Set.univ : Set Prop)) _ _⟩,
    fun _ _ => Subsingleton.elim (α := A ⟶ ({False} : Set Prop)) _ _⟩

/-- Non-instance: the open point `h_{True} → h_Prop` is not partially proper: the square from
`Spa° = {True}` to `h_{True}` over `Spa = Prop → h_Prop` has no lift `Prop → {True}`. -/
theorem not_isPartiallyProper_true :
    ¬ sierpLocus.IsPartiallyProper
      (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) := by
  intro h
  obtain ⟨c, -, -⟩ := h.existsUnique_lift Set.univ trivial (homOfLE Set.inter_subset_right)
    (𝟙 _) (Subsingleton.elim (α := Set.univ ∩ {True} ⟶ (Set.univ : Set Prop)) _ _)
  have : (False : Prop) ∈ ({True} : Set Prop) :=
    leOfHom (show (Set.univ : Set Prop) ⟶ {True} from c) (Set.mem_univ False)
  exact cast (Set.mem_singleton_iff.1 this).symm trivial

end AlgebraicGeometry.Perfectoid.PerfdData

open CategoryTheory Opposite Limits Topology

namespace NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism

/-- The one-point profinite set. -/
abbrev pt : Profinite.{0} := Profinite.of PUnit

/-- The two-point profinite set `{0, 1}`. -/
abbrev two : Profinite.{0} := Profinite.of (Fin 2)

/-- The profinite v-site as `PerfdData`: `|S|` is the profinite set `S`, `𝒪(S) = C(S, ℤ)`, every
object is affinoid, and the open immersions are the open embeddings. -/
def prof : _root_.AlgebraicGeometry.Perfectoid.PerfdData.{1, 0, 0} Profinite.{0} where
  space := Profinite.toTopCat
  ring := Profinite.toTopCat.op ⋙ TopCat.commRingYoneda.obj (TopCommRingCat.of ℤ)
  IsAffinoid _ := True
  openImmersion := fun _ _ f => IsOpenEmbedding f
  isOpenEmbedding _ hf := hf
  compactSpace {X} _ := (inferInstance : CompactSpace X)
  exists_point {X Y Z} f g x y h :=
    ⟨pt, PUnit.unit, CompHausLike.ofHom _ (ContinuousMap.const _ x),
      CompHausLike.ofHom _ (ContinuousMap.const _ y),
      by ext; exact h, rfl, rfl⟩

/-- The presieve on `X` of a set of arrows into `X`. -/
def arrows {X : Profinite.{0}} (A : Set (Σ Z : Profinite.{0}, Z ⟶ X)) : Presieve X :=
  fun Z f => (⟨Z, f⟩ : Σ Z : Profinite.{0}, Z ⟶ X) ∈ A

/-- Every v-covering sieve of a profinite set contains finitely many arrows that already generate
a v-covering sieve (compactness of open covers). -/
theorem exists_finite {X : Profinite.{0}} {S : Sieve X} (hS : S ∈ prof.vTopology X) :
    ∃ A : Set (Σ Z : Profinite.{0}, Z ⟶ X), A.Finite ∧ (∀ a ∈ A, S a.2) ∧
      Sieve.generate (arrows A) ∈ prof.vTopology X := by
  change prof.vPrecoverage.Saturate X S at hS
  induction hS with
  | of X R hR =>
    rcases hR with ⟨hopen, hcov⟩ | ⟨W, f, rfl, -, -, hsurj⟩
    · choose Z f hf hx using hcov
      have : CompactSpace (prof.space.obj X) := prof.compactSpace trivial
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
        (fun y => Set.range (prof.space.map (f y)))
        (fun y => (prof.isOpenEmbedding _ (hopen _ (hf y))).isOpen_range)
        (fun y _ => Set.mem_iUnion.2 ⟨y, hx y⟩)
      refine ⟨(fun y => (⟨Z y, f y⟩ : Σ Z : Profinite.{0}, Z ⟶ X)) '' (t : Set _),
        t.finite_toSet.image _, ?_, ?_⟩
      · rintro _ ⟨y, -, rfl⟩
        exact Sieve.le_generate R _ _ (hf y)
      · refine Precoverage.Saturate.of _ _ (Or.inl ⟨?_, fun x => ?_⟩)
        · rintro W g ⟨y, -, hy⟩
          obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hy
          cases hy
          exact hopen _ (hf y)
        · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
          exact ⟨Z y, f y, ⟨y, hy, rfl⟩, hxy⟩
    · refine ⟨{⟨W, f⟩}, Set.finite_singleton _, ?_, ?_⟩
      · rintro _ rfl
        exact Sieve.le_generate _ _ _ Presieve.singleton.mk
      · refine prof.vTopology.superset_covering (Sieve.generate_mono ?_)
          (Precoverage.Saturate.of _ _ (Or.inr ⟨W, f, rfl, trivial, trivial, hsurj⟩))
        rintro _ _ ⟨⟩
        exact rfl
  | top X =>
    exact ⟨{⟨X, 𝟙 X⟩}, Set.finite_singleton _, fun _ _ => trivial,
      prof.vTopology.superset_covering
        (fun _ g _ => ⟨_, g, 𝟙 X, Set.mem_singleton _, Category.comp_id g⟩)
        (prof.vTopology.top_mem X)⟩
  | pullback X S _ Y g ih =>
    obtain ⟨A, hAfin, hAS, hAcov⟩ := ih
    refine ⟨(fun a => (⟨pullback a.2 g, pullback.snd a.2 g⟩ : Σ Z : Profinite.{0}, Z ⟶ Y)) '' A,
      hAfin.image _, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      change S (pullback.snd a.2 g ≫ g)
      rw [← pullback.condition]
      exact S.downward_closed (hAS a ha) _
    · refine prof.vTopology.superset_covering ?_ (prof.vTopology.pullback_stable g hAcov)
      rintro T h ⟨T', k, f', hf', hk⟩
      exact ⟨_, pullback.lift k h hk, pullback.snd f' g, ⟨⟨T', f'⟩, hf', rfl⟩,
        pullback.lift_snd _ _ _⟩
  | transitive X S R _ _ ihS ihR =>
    obtain ⟨A, hAfin, hAS, hAcov⟩ := ihS
    choose B hBfin hBR hBcov using ihR
    refine ⟨⋃ (a) (ha : a ∈ A), (fun b => (⟨b.1, b.2 ≫ a.2⟩ : Σ Z : Profinite.{0}, Z ⟶ X)) ''
      B (hAS a ha), hAfin.biUnion' fun a ha => (hBfin (hAS a ha)).image _, ?_, ?_⟩
    · intro d hd
      obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ha, ∃ b ∈ B (hAS a ha), _ = d := by
        simpa only [Set.mem_iUnion, Set.mem_image] using hd
      exact hBR _ b hb
    · refine prof.vTopology.transitive hAcov _ ?_
      rintro T h ⟨T', k, f', hf', rfl⟩
      rw [Sieve.pullback_comp]
      refine prof.vTopology.pullback_stable k
        (prof.vTopology.superset_covering ?_ (hBcov (hAS ⟨T', f'⟩ hf')))
      rintro V m ⟨V', n, b, hb, rfl⟩
      refine ⟨V', n, b ≫ f', ?_, (Category.assoc _ _ _).symm⟩
      exact Set.mem_iUnion₂.2 ⟨⟨T', f'⟩, hf', ⟨V', b⟩, hb, rfl⟩

/-- A presheaf with a section `w ∈ F(W)` of which every section is a pullback is quasicompact. -/
theorem isQuasiCompact_of_surjective {F : Profinite.{0}ᵒᵖ ⥤ Type} {W : Profinite.{0}}
    (e : yoneda.obj W ⟶ F) (he : ∀ T, Function.Surjective (e.app T)) :
    prof.IsQuasiCompact F := by
  classical
  intro ι X s hs
  set w := e.app (op W) (𝟙 W)
  obtain ⟨A, hAfin, hAS, hAcov⟩ := exists_finite (hs W w)
  have hAS' : ∀ a ∈ A, ∃ (Y : Profinite.{0}) (k : a.1 ⟶ Y) (g' : Y ⟶ W),
      (∃ (j : ι) (h : Y ⟶ X j), F.map h.op (s j) = F.map g'.op w) ∧ k ≫ g' = a.2 := hAS
  choose Y k g' hg' hk using hAS'
  choose i h hh using hg'
  have htfin : {j | ∃ a, ∃ ha : a ∈ A, i a ha = j}.Finite := hAfin.dependent_image i
  refine ⟨htfin.toFinset, fun T x => ?_⟩
  obtain ⟨g, rfl⟩ := he (op T) x
  have hg : e.app (op T) g = F.map g.op w := by
    rw [← NatTrans.naturality_apply]
    simp
  rw [hg]
  refine prof.vTopology.superset_covering ?_ (prof.vTopology.pullback_stable g hAcov)
  rintro T'' m ⟨T', n, f', ha, hn⟩
  have hf' : (⟨T', f'⟩ : Σ Z : Profinite.{0}, Z ⟶ W) ∈ A := ha
  have hkf : k _ hf' ≫ g' _ hf' = f' := hk _ hf'
  refine Sieve.le_generate _ _ _ ⟨⟨i _ hf', htfin.mem_toFinset.2 ⟨_, hf', rfl⟩⟩,
    n ≫ k _ hf' ≫ h _ hf', ?_⟩
  calc F.map (n ≫ k _ hf' ≫ h _ hf').op (s (i _ hf'))
      = F.map (n ≫ k _ hf').op (F.map (h _ hf').op (s (i _ hf'))) := by simp
    _ = F.map (n ≫ k _ hf').op (F.map (g' _ hf').op w) := congrArg _ (hh _ hf')
    _ = F.map (n ≫ k _ hf' ≫ g' _ hf').op w := by simp
    _ = F.map (m ≫ g).op w := by rw [hkf, hn]
    _ = F.map m.op (F.map g.op w) := by simp

/-- A presheaf isomorphic to a representable one is quasicompact. -/
theorem isQuasiCompact_of_iso {F : Profinite.{0}ᵒᵖ ⥤ Type} {W : Profinite.{0}}
    (e : yoneda.obj W ≅ F) : prof.IsQuasiCompact F :=
  isQuasiCompact_of_surjective e.hom fun T => (e.app T).toEquiv.surjective

/-- Every map of representables is quasicompact (`h_A ×_{h_B} h_X = h_{A ×_B X}`). -/
theorem isQuasiCompactMap_yoneda {A B : Profinite.{0}} (i : A ⟶ B) :
    prof.IsQuasiCompactMap (yoneda.map i) := by
  intro X s _
  obtain ⟨σ, rfl⟩ := yoneda.map_surjective s
  exact isQuasiCompact_of_iso (PreservesPullback.iso yoneda i σ)

/-- An isomorphism is quasicompact. -/
theorem isQuasiCompactMap_of_isIso {G F : Profinite.{0}ᵒᵖ ⥤ Type} (f : G ⟶ F) [IsIso f] :
    prof.IsQuasiCompactMap f :=
  fun _ s _ => isQuasiCompact_of_iso (asIso (pullback.snd f s)).symm

/-- `|A|` for the identity presentation of `h_A` is `A` itself. -/
def quotHomeo (A : Profinite.{0}) :
    prof.UnderlyingSpace (𝟙 (yoneda.obj A)) ≃ₜ prof.space.obj A where
  toFun := Quot.lift id (by
    rintro _ _ ⟨T, t, a, b, hab, rfl, rfl⟩
    obtain rfl : a = b := hab
    rfl)
  invFun := Quot.mk _
  left_inv := by intro z; induction z using Quot.ind; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- An injective map `i : A → B` of profinite sets gives a closed immersion `h_A → h_B`. -/
theorem isClosedImmersion_of_injective {A B : Profinite.{0}} (i : A ⟶ B)
    (hi : Function.Injective i) : prof.IsClosedImmersion (yoneda.map i) := by
  have : Mono i := (CompHausLike.mono_iff_injective i).2 hi
  refine ⟨isQuasiCompactMap_yoneda i, fun T a b h => (cancel_mono i).1 h, A, 𝟙 _, B, 𝟙 _,
    inferInstance, inferInstance, (quotHomeo B).symm ∘ prof.space.map i ∘ quotHomeo A, ?_, ?_⟩
  · intro W w a b hab
    obtain rfl : a ≫ i = b := hab
    rfl
  · have : CompactSpace (prof.space.obj A) := prof.compactSpace trivial
    have : T2Space (prof.space.obj B) := (inferInstance : T2Space B)
    have hc : IsClosedEmbedding (prof.space.map i) :=
      (prof.space.map i).hom.continuous.isClosedEmbedding hi
    exact (quotHomeo B).symm.isClosedEmbedding.comp (hc.comp (quotHomeo A).isClosedEmbedding)

/-- The profinite set `{0, 1}²`. -/
abbrev square : Profinite.{0} := Profinite.of (Fin 2 × Fin 2)

/-- The diagonal `Δ : {0, 1} → {0, 1}²`. -/
def diag : two ⟶ square :=
  CompHausLike.ofHom _ ((ContinuousMap.id (Fin 2)).prodMk (ContinuousMap.id (Fin 2)))

/-- The diagonal `Δ : {0, 1} → {0, 1}²` is injective. -/
theorem diag_injective : Function.Injective diag := fun _ _ h => congrArg Prod.fst h

/-- The diagonal `h_{0,1} → h_{0,1}²` of the two-point profinite set is a closed immersion.
Both spaces are finite and discrete, so closedness of the image is automatic; on `prof` every
injective map of representables is a closed immersion (`isClosedImmersion_of_injective`). -/
theorem isClosedImmersion_diag : prof.IsClosedImmersion (yoneda.map diag) :=
  isClosedImmersion_of_injective diag diag_injective

/-- A monomorphism out of a representable is separated: its diagonal is an isomorphism. -/
theorem isSeparated_of_mono {A : Profinite.{0}} {F : Profinite.{0}ᵒᵖ ⥤ Type}
    (f : yoneda.obj A ⟶ F) [Mono f] : prof.IsSeparated f := by
  obtain ⟨φ, hφ⟩ := prof.exists_homeomorph_of_isIso (pullback.diagonal f) (pullback.diagonal f)
  exact ⟨isQuasiCompactMap_of_isIso _, fun T => (mono_iff_injective _).1 inferInstance,
    A, _, A, _, inferInstance, inferInstance, φ, hφ, φ.isClosedEmbedding⟩

/-- Sections of a pullback of presheaves are determined by their two projections. -/
theorem pullback_obj_ext {F G H : Profinite.{0}ᵒᵖ ⥤ Type} {f : F ⟶ H} {g : G ⟶ H}
    {T : Profinite.{0}ᵒᵖ} {z z' : (pullback f g).obj T}
    (h1 : (pullback.fst f g).app T z = (pullback.fst f g).app T z')
    (h2 : (pullback.snd f g).app T z = (pullback.snd f g).app T z') : z = z' := by
  apply (pullbackObjIso f g T ≪≫ Types.pullbackIsoPullback _ _).toEquiv.injective
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have k1 : ∀ w, pullback.fst (f.app T) (g.app T) ((pullbackObjIso f g T).hom w) =
        (pullback.fst f g).app T w := fun w =>
      ConcreteCategory.congr_hom (pullbackObjIso_hom_comp_fst f g T) w
    simpa [k1] using h1
  · have k2 : ∀ w, pullback.snd (f.app T) (g.app T) ((pullbackObjIso f g T).hom w) =
        (pullback.snd f g).app T w := fun w =>
      ConcreteCategory.congr_hom (pullbackObjIso_hom_comp_snd f g T) w
    simpa [k2] using h2

/-- The constant map `pt → X` at a point `p`. -/
def cst {X : Profinite.{0}} (p : X) : pt ⟶ X := CompHausLike.ofHom _ (ContinuousMap.const _ p)

/-- Points of `|X|` identified in `|F|` (for `x : h_X → F`) have the same image in `F(pt)`. -/
theorem app_cst_eq {F : Profinite.{0}ᵒᵖ ⥤ Type} {X : Profinite.{0}} (x : yoneda.obj X ⟶ F)
    {p q : prof.space.obj X} (h : (Quot.mk _ p : prof.UnderlyingSpace x) = Quot.mk _ q) :
    x.app (op pt) (cst p) = x.app (op pt) (cst q) := by
  let ev : prof.UnderlyingSpace x → F.obj (op pt) := Quot.lift (fun p => x.app (op pt) (cst p)) (by
    rintro _ _ ⟨T, t, a, b, hab, rfl, rfl⟩
    have ha : cst (prof.space.map a t) = cst t ≫ a := rfl
    have hb : cst (prof.space.map b t) = cst t ≫ b := rfl
    change x.app (op pt) (cst (prof.space.map a t)) = x.app (op pt) (cst (prof.space.map b t))
    rw [ha, hb]
    have na := NatTrans.naturality_apply x (cst t).op a
    have nb := NatTrans.naturality_apply x (cst t).op b
    exact na.trans ((congrArg (F.map (cst t).op) hab).trans nb.symm))
  exact congrArg ev h

/-- The collapse `{0, 1} → pt`. -/
def collapse : two ⟶ pt := CompHausLike.ofHom _ (ContinuousMap.const _ PUnit.unit)

/-- Non-instance: the collapse `h_{0,1} → h_pt` is not injective on `pt`-points, so it is not a
closed immersion. -/
theorem not_isClosedImmersion_collapse : ¬ prof.IsClosedImmersion (yoneda.map collapse) := by
  intro h
  have h01 : cst (X := two) (0 : Fin 2) = cst (X := two) (1 : Fin 2) :=
    h.injective (op pt)
      (show cst (X := two) (0 : Fin 2) ≫ collapse = cst (X := two) (1 : Fin 2) ≫ collapse by
        ext)
  exact absurd (ConcreteCategory.congr_hom h01 PUnit.unit) (by decide)

/-- Every map `i : A → B` of profinite sets gives a universally closed `h_A → h_B`: the base
change along `F' → h_B` is presented by the fibre product `A ×_B X`, a compact space. -/
theorem isUniversallyClosed_yoneda {A B : Profinite.{0}} (i : A ⟶ B) :
    prof.IsUniversallyClosed (yoneda.map i) := by
  intro F' g _ X x hx
  obtain ⟨σ, hσ⟩ := yoneda.map_surjective (x ≫ g)
  have hgx : ∀ {T : Profinite.{0}} (c : T ⟶ X), g.app _ (x.app _ c) = c ≫ σ := fun c =>
    (congrArg (fun t : yoneda.obj X ⟶ yoneda.obj B => t.app _ c) hσ).symm
  let y : yoneda.obj (pullback i σ) ⟶ pullback (yoneda.map i) g :=
    pullback.lift (yoneda.map (pullback.fst i σ)) (yoneda.map (pullback.snd i σ) ≫ x) (by
      rw [Category.assoc, ← hσ, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
  have hy1 : ∀ {T : Profinite.{0}} (a : T ⟶ pullback i σ),
      (pullback.fst (yoneda.map i) g).app _ (y.app _ a) = a ≫ pullback.fst i σ := fun a =>
    congrArg (fun t : yoneda.obj (pullback i σ) ⟶ yoneda.obj A => t.app _ a)
      (pullback.lift_fst _ _ _)
  have hy2 : ∀ {T : Profinite.{0}} (a : T ⟶ pullback i σ),
      (pullback.snd (yoneda.map i) g).app _ (y.app _ a) = x.app _ (a ≫ pullback.snd i σ) :=
    fun a => congrArg (fun t : yoneda.obj (pullback i σ) ⟶ F' => t.app _ a)
      (pullback.lift_snd _ _ _)
  have : CompactSpace (prof.space.obj (pullback i σ)) := prof.compactSpace trivial
  have : T2Space (prof.space.obj X) := (inferInstance : T2Space X)
  let φ : prof.UnderlyingSpace y → prof.UnderlyingSpace x :=
    Quot.lift (fun p => Quot.mk _ (prof.space.map (pullback.snd i σ) p)) (by
      rintro _ _ ⟨T, t, a, b, hab, rfl, rfl⟩
      refine Quot.sound ⟨T, t, a ≫ pullback.snd i σ, b ≫ pullback.snd i σ, ?_, rfl, rfl⟩
      rw [← hy2, ← hy2, hab])
  refine ⟨pullback i σ, y, ⟨fun {T} z => ?_⟩, φ, ?_, ?_⟩
  ·
    refine prof.vTopology.superset_covering ?_
      (Presheaf.imageSieve_mem prof.vTopology x ((pullback.snd (yoneda.map i) g).app _ z))
    rintro T' h ⟨c, hc⟩
    set a : T ⟶ A := (pullback.fst (yoneda.map i) g).app _ z
    have hcond : (h ≫ a) ≫ i = c ≫ σ := by
      rw [← hgx, hc, NatTrans.naturality_apply]
      have := congrArg (fun t : pullback (yoneda.map i) g ⟶ yoneda.obj B => t.app _ z)
        (pullback.condition (f := yoneda.map i) (g := g))
      simp only [NatTrans.comp_app_apply] at this
      rw [← this]
      simp [a]
    refine ⟨pullback.lift (h ≫ a) c hcond, pullback_obj_ext ?_ ?_⟩
    · rw [hy1, pullback.lift_fst, NatTrans.naturality_apply]
      simp [a]
    · rw [hy2, pullback.lift_snd, hc, NatTrans.naturality_apply]
  · intro W w a b hab
    refine Quot.sound ⟨W, w, a ≫ pullback.snd i σ, b, ?_, rfl, rfl⟩
    rw [← hy2]
    exact hab
  · intro K hK
    rw [← isQuotientMap_quot_mk.isClosed_preimage]
    have hK' : IsClosed (Quot.mk _ ⁻¹' K : Set (prof.space.obj (pullback i σ))) :=
      hK.preimage continuous_quot_mk
    have key : Quot.mk _ ⁻¹' (φ '' K) =
        prof.space.map (pullback.snd i σ) '' (Quot.mk _ ⁻¹' K) := by
      ext x'
      constructor
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨p, rfl⟩ := Quot.exists_rep z
        have hx1 := app_cst_eq x hzx
        have heq : cst (pullback.fst i σ p) ≫ i = cst x' ≫ σ := by
          rw [← hgx, ← hx1, hgx]
          ext u
          exact ConcreteCategory.congr_hom (pullback.condition (f := i) (g := σ)) p
        refine ⟨pullback.lift _ _ heq PUnit.unit, ?_, ?_⟩
        · change Quot.mk _ _ ∈ K
          convert hz using 1
          refine Quot.sound ⟨pt, PUnit.unit, pullback.lift _ _ heq, cst p,
            pullback_obj_ext ?_ ?_, rfl, rfl⟩
          · rw [hy1, hy1, pullback.lift_fst]
            rfl
          · rw [hy2, hy2, pullback.lift_snd]
            exact hx1.symm
        · exact ConcreteCategory.congr_hom (pullback.lift_snd _ _ heq) PUnit.unit
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quot.mk _ p, hp, rfl⟩
    rw [key]
    exact (hK'.isCompact.image (prof.space.map (pullback.snd i σ)).hom.continuous).isClosed

/-- An injective map `i : A → B` of profinite sets gives a proper `h_A → h_B`. -/
theorem isProper_of_injective {A B : Profinite.{0}} (i : A ⟶ B) (hi : Function.Injective i) :
    prof.IsProper (yoneda.map i) := by
  have : Mono i := (CompHausLike.mono_iff_injective i).2 hi
  exact ⟨isQuasiCompactMap_yoneda i, isSeparated_of_mono _, isUniversallyClosed_yoneda i⟩

/-- The diagonal `h_{0,1} → h_{0,1}²` of the two-point profinite set is proper
(quasicompact, separated, universally closed). -/
theorem isProper_diag : prof.IsProper (yoneda.map diag) :=
  isProper_of_injective diag diag_injective

/-- Evaluation of a global section of `𝒪(X) = C(X, ℤ)` at a point. -/
def ev {X : Profinite.{0}} (φ : prof.ring.obj (op X)) (x : X) : ℤ :=
  (show Profinite.toTopCat.obj X ⟶ (forget₂ TopCommRingCat TopCat).obj (TopCommRingCat.of ℤ)
    from φ) x

/-- Evaluation commutes with restriction along a map of profinite sets. -/
theorem ev_map {X Y : Profinite.{0}} (g : Y ⟶ X) (φ : prof.ring.obj (op X)) (y : Y) :
    ev (prof.ring.map g.op φ) y = ev φ (g y) := rfl

/-- Global sections of `𝒪(X) = C(X, ℤ)` agreeing at every point are equal. -/
theorem ev_injective {X : Profinite.{0}} {φ ψ : prof.ring.obj (op X)}
    (h : ∀ x, ev φ x = ev ψ x) : φ = ψ :=
  TopCat.ext h

/-- The indicator function of a clopen subset, as a global section of `𝒪(X) = C(X, ℤ)`. -/
noncomputable def chi {X : Profinite.{0}} {U : Set X} (hU : IsClopen U) : prof.ring.obj (op X) :=
  TopCat.ofHom (LocallyConstant.charFn ℤ hU).toContinuousMap

/-- The indicator of a clopen set is `1` on the set. -/
theorem ev_chi_of_mem {X : Profinite.{0}} {U : Set X} (hU : IsClopen U) {x : X} (hx : x ∈ U) :
    ev (chi hU) x = 1 :=
  (LocallyConstant.charFn_eq_one ℤ x hU).2 hx

/-- The indicator of a clopen set vanishes off the set. -/
theorem ev_chi_of_notMem {X : Profinite.{0}} {U : Set X} (hU : IsClopen U) {x : X}
    (hx : x ∉ U) : ev (chi hU) x = 0 :=
  (LocallyConstant.charFn_eq_zero ℤ x hU).2 hx

/-- A map `g : Y → X` of profinite sets with `g^* : C(X, ℤ) → C(Y, ℤ)` bijective is bijective
(Stone duality: clopen indicators separate points and closed sets). -/
theorem bijective_of_isIso_ring {X Y : Profinite.{0}} (g : Y ⟶ X) [IsIso (prof.ring.map g.op)] :
    Function.Bijective g := by
  have hb := ConcreteCategory.bijective_of_isIso (prof.ring.map g.op)
  constructor
  · intro y₁ y₂ h
    by_contra hne
    obtain ⟨V, hV, hy₁, hV₂⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
      (show y₁ ∈ ({y₂}ᶜ : Set Y) from hne) isOpen_compl_singleton
    obtain ⟨φ, hφ⟩ := hb.2 (chi hV)
    have e₁ := ev_map g φ y₁
    have e₂ := ev_map g φ y₂
    rw [hφ, ev_chi_of_mem hV hy₁] at e₁
    rw [hφ, ev_chi_of_notMem hV fun h' => hV₂ h' rfl, ← h, ← e₁] at e₂
    exact one_ne_zero e₂.symm
  · intro x
    by_contra hx
    have hc : IsClosed (Set.range g) := (isCompact_range g.hom.hom.continuous).isClosed
    obtain ⟨U, hU, hxU, hUr⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
      (show x ∈ (Set.range g)ᶜ from fun ⟨y, hy⟩ => hx ⟨y, hy⟩) hc.isOpen_compl
    have h0 : prof.ring.map g.op (chi hU) = prof.ring.map g.op (chi isClopen_empty) := by
      refine ev_injective fun y => ?_
      rw [ev_map, ev_map, ev_chi_of_notMem hU fun h' => hUr h' ⟨y, rfl⟩,
        ev_chi_of_notMem isClopen_empty (Set.notMem_empty _)]
    have := congrArg (fun φ => ev φ x) (hb.1 h0)
    simp only [ev_chi_of_mem hU hxU, ev_chi_of_notMem isClopen_empty (Set.notMem_empty _)] at this
    exact one_ne_zero this

/-- The power-bounded locus of the profinite v-site: `X° = X`. For `S × Spa(C, 𝒪_C)`,
`R = C(S, C)` and `R⁺ = C(S, 𝒪_C) = R°`; minimality holds because a map of profinite sets that
is an isomorphism on `C(·, ℤ)` is a homeomorphism. -/
def profLocus : prof.PowerBoundedLocus where
  obj X := X
  ι X := 𝟙 X
  isAffinoid _ := trivial
  isIso_ring X := by
    rw [op_id, CategoryTheory.Functor.map_id]
    infer_instance
  isEmbedding X := by
    rw [CategoryTheory.Functor.map_id]
    exact IsEmbedding.id
  minimal {X Y} g _ _ hg := by
    have : IsIso g := CompHausLike.isIso_of_bijective g (bijective_of_isIso_ring g)
    exact ⟨inv g, IsIso.inv_hom_id g⟩

/-- An injective map `i : A → B` of profinite sets gives a partially proper `h_A → h_B`. -/
theorem isPartiallyProper_of_injective {A B : Profinite.{0}} (i : A ⟶ B)
    (hi : Function.Injective i) : profLocus.IsPartiallyProper (yoneda.map i) := by
  have : Mono i := (CompHausLike.mono_iff_injective i).2 hi
  refine ⟨isQuasiCompactMap_of_isIso _, fun X _ a b hab => ?_⟩
  change X ⟶ A at a
  change X ⟶ B at b
  change a ≫ i = 𝟙 X ≫ b at hab
  refine ⟨a, ⟨Category.id_comp a, hab.trans (Category.id_comp b)⟩, fun c hc => ?_⟩
  exact (Category.id_comp (c : X ⟶ A)).symm.trans hc.1

/-- The diagonal `h_{0,1} → h_{0,1}²` of the two-point profinite set is partially proper for
the power-bounded locus `profLocus`. -/
theorem isPartiallyProper_diag : profLocus.IsPartiallyProper (yoneda.map diag) :=
  isPartiallyProper_of_injective diag diag_injective

end NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism

namespace AlgebraicGeometry.Perfectoid.PerfdData.Prof

open CategoryTheory Opposite Limits
open NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism (prof two square diag collapse cst
  isClosedImmersion_of_injective isProper_of_injective isQuasiCompact_of_iso
  isQuasiCompactMap_yoneda isUniversallyClosed_yoneda)

/-- The diagonal `h_{0,1} → h_{0,1}²` on the profinite test site `prof` (`𝒪(S) = C(S, ℤ)`; a
stand-in for `S ↦ S × Spa(C, 𝒪_C)`, not formalized as such) is a closed immersion.
Closed immersions are as in Scholze–Weinstein, *Berkeley lectures on p-adic geometry*,
Definition 17.4.2, printed page 155, pdf page 165.
On this site every injective map of profinite sets is a closed immersion
(`isClosedImmersion_of_injective`), so closedness cannot fail here; it fails at
`not_isClosedImmersion_true` on the Sierpiński site. -/
theorem isClosedImmersion_diag : prof.IsClosedImmersion (yoneda.map diag) :=
  NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism.isClosedImmersion_diag

/-- The diagonal `h_{0,1} → h_{0,1}²` on the profinite test site is proper: quasicompact,
separated (its diagonal is an isomorphism, `Δ` being a monomorphism), and universally closed (as
is every map of representables on `prof`).
Properness is in the sense of Scholze–Weinstein, *Berkeley lectures on p-adic geometry*,
Definition 17.4.5, printed page 156, pdf page 166: quasicompact, separated and universally closed.
`Δ` is a monomorphism, so `separated` holds because its diagonal is an isomorphism; every map of
profinite sets is universally closed (`isUniversallyClosed_yoneda`). The clause-exact
non-example is `not_isProper_true` on the Sierpiński site. -/
theorem isProper_diag : prof.IsProper (yoneda.map diag) :=
  NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism.isProper_diag

/-- Identification on points: on a point `pt → {0, 1}` at `i`, the map `h_{0,1} → h_{0,1}²` gives
the point `(i, i)` of `{0, 1}²`. -/
theorem diag_app_cst (i : Fin 2) :
    (yoneda.map diag).app _ (cst (X := two) i) = cst (X := square) (i, i) := by
  change cst (X := two) i ≫ diag = cst (X := square) (i, i)
  ext <;> rfl

/-- Both sides of the source's Corollary 17.4.8 (2) hold at `Δ`, with the one point `pt` standing
for the source's `(C, 𝒪_C)`-points. Each side is proved separately; neither implication is
derived from the other, so the equivalence itself is not tested here (it is tested site-wide in
`isClosedImmersion_yoneda_iff`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Corollary 17.4.8 (2), printed
page 157, pdf page 167. The corollary characterises closed immersions as the proper maps that are
injective on points.
-/
theorem isClosedImmersion_diag_iff :
    prof.IsClosedImmersion (yoneda.map diag) ↔ prof.IsProper (yoneda.map diag) ∧
      Function.Injective
        ((yoneda.map diag).app (op (Profinite.of PUnit))) :=
  ⟨fun h => ⟨isProper_diag, h.injective _⟩, fun _ => isClosedImmersion_diag⟩

/-- Corollary 17.4.8 (2) for every map of representables of `prof`, with the one point `pt`
standing for the source's `(C, 𝒪_C)`-points: `h_A → h_B` is a closed immersion exactly when it
is proper and injective on `pt`-points. Both directions pass through injectivity of `i`.
The reverse arrow does not use properness.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Corollary 17.4.8 (2), printed
page 157, pdf page 167. The corollary characterises closed immersions as the proper maps that are
injective on points.
-/
theorem isClosedImmersion_yoneda_iff {A B : Profinite.{0}} (i : A ⟶ B) :
    prof.IsClosedImmersion (yoneda.map i) ↔ prof.IsProper (yoneda.map i) ∧
      Function.Injective ((yoneda.map i).app (op (Profinite.of PUnit))) := by
  have key : Function.Injective ((yoneda.map i).app (op (Profinite.of PUnit))) →
      Function.Injective i := fun h a b hab => by
    have hc : cst a = cst b := h (show cst a ≫ i = cst b ≫ i by ext; exact hab)
    exact ConcreteCategory.congr_hom hc PUnit.unit
  exact ⟨fun h => ⟨isProper_of_injective i (key (h.injective _)), h.injective _⟩,
    fun h => isClosedImmersion_of_injective i (key h.2)⟩

/-- Separation from the identity, the degenerate proper map on record: `h_{0,1} → h_{0,1}²` is
not an isomorphism, because the point `(0, 1)` of `{0, 1}²` is not on the diagonal. -/
theorem not_isIso_diag : ¬ IsIso (yoneda.map diag) := by
  intro h
  have hb := (isIso_iff_bijective
    ((yoneda.map diag).app (op (Profinite.of PUnit)))).1
    inferInstance
  obtain ⟨g, hg⟩ := hb.2 (cst (X := square) ((0 : Fin 2), (1 : Fin 2)))
  have hg' : g ≫ diag = cst (X := square) ((0 : Fin 2), (1 : Fin 2)) := hg
  have hu := ConcreteCategory.congr_hom hg' PUnit.unit
  have h1 := congrArg Prod.fst hu
  have h2 := congrArg Prod.snd hu
  have e : (0 : Fin 2) = 1 := h1.symm.trans h2
  exact absurd e (by decide)

/-- The failing competitor: the collapse `h_{0,1} → h_pt` is not a closed immersion, because it
is not injective on points. -/
theorem not_isClosedImmersion_collapse : ¬ prof.IsClosedImmersion (yoneda.map collapse) :=
  NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism.not_isClosedImmersion_collapse

/-- An injective map `i : A → B` of profinite sets, followed by an isomorphism `h_B ≅ F`, is a
closed immersion `h_A → F`. -/
theorem isClosedImmersion_yoneda_comp_iso {A B : Profinite.{0}} {F : Profinite.{0}ᵒᵖ ⥤ Type}
    (i : A ⟶ B) (hi : Function.Injective i) (e : yoneda.obj B ≅ F) :
    prof.IsClosedImmersion (yoneda.map i ≫ e.hom) := by
  have hc := isClosedImmersion_of_injective i hi
  obtain ⟨Y, y, X, x, hy, hx, φ, hφ, hcl⟩ := hc.isClosedEmbedding
  have hinj : ∀ T, Function.Injective (e.hom.app T) := fun T => (e.app T).toEquiv.injective
  let H : prof.UnderlyingSpace x ≃ₜ prof.UnderlyingSpace (x ≫ e.hom) :=
    { toFun := Quot.lift (Quot.mk _) fun p q r => Quot.sound (by
        obtain ⟨T, t, a, b, hab, rfl, rfl⟩ := r
        exact ⟨T, t, a, b, congrArg (e.hom.app _) hab, rfl, rfl⟩)
      invFun := Quot.lift (Quot.mk _) fun p q r => Quot.sound (by
        obtain ⟨T, t, a, b, hab, rfl, rfl⟩ := r
        exact ⟨T, t, a, b, hinj _ hab, rfl, rfl⟩)
      left_inv := by intro z; induction z using Quot.ind; rfl
      right_inv := by intro z; induction z using Quot.ind; rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }
  refine ⟨fun X' s _ => ?_, fun T a b h => hc.injective T (hinj T h), Y, y, X, x ≫ e.hom, hy,
    inferInstance, H ∘ φ, fun W w a b hab => ?_, H.isClosedEmbedding.comp hcl⟩
  · obtain ⟨σ, hσ⟩ := yoneda.map_surjective (s ≫ e.inv)
    exact isQuasiCompact_of_iso (PreservesPullback.iso yoneda i σ ≪≫
      asIso (pullback.map (yoneda.map i) (yoneda.map σ) (yoneda.map i ≫ e.hom) s (𝟙 _) (𝟙 _)
        e.hom (by simp only [Category.id_comp])
        (by rw [hσ]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.id_comp])))
  · change H (φ _) = _
    rw [hφ W w a b (hinj _ hab)]
    rfl

/-- The collapse `h_{0,1} → h_pt` is proper: quasicompact, separated (its diagonal is the
diagonal of `{0, 1}` over a point, a closed immersion, tested in earnest since the collapse is
not a monomorphism), and universally closed. -/
theorem isProper_collapse : prof.IsProper (yoneda.map collapse) := by
  have k : ∀ z, pullback.fst collapse collapse (pullback.diagonal collapse z) = z := fun z =>
    ConcreteCategory.congr_hom (pullback.diagonal_fst collapse) z
  have hd : yoneda.map (pullback.diagonal collapse) ≫
      (PreservesPullback.iso yoneda collapse collapse).hom =
        pullback.diagonal (yoneda.map collapse) := by
    apply pullback.hom_ext <;>
      simp only [PreservesPullback.iso_hom, Category.assoc, pullbackComparison_comp_fst,
        pullbackComparison_comp_snd, ← Functor.map_comp, pullback.diagonal_fst,
        pullback.diagonal_snd, CategoryTheory.Functor.map_id]
  refine ⟨isQuasiCompactMap_yoneda collapse, ?_, isUniversallyClosed_yoneda collapse⟩
  change prof.IsClosedImmersion (pullback.diagonal (yoneda.map collapse))
  rw [← hd]
  exact isClosedImmersion_yoneda_comp_iso _
    (fun a b h => (k a).symm.trans ((congrArg _ h).trans (k b))) _

/-- Separation of proper from closed immersion, as Corollary 17.4.8 (2) predicts when injectivity
on points fails: the collapse `h_{0,1} → h_pt` is proper but not a closed immersion. -/
theorem isProper_and_not_isClosedImmersion_collapse :
    prof.IsProper (yoneda.map collapse) ∧ ¬ prof.IsClosedImmersion (yoneda.map collapse) :=
  ⟨isProper_collapse, not_isClosedImmersion_collapse⟩

/-- The identity family `X° = X` of the profinite v-site. It is a lawful power-bounded locus
there, because `R⁺ = R°` on `S × Spa(C, 𝒪_C)`. It is booked degenerate: its map is the identity,
and with it the lifting clause of partial properness holds for every map. -/
def profLocus : prof.PowerBoundedLocus :=
  NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism.profLocus

/-- The diagonal `h_{0,1} → h_{0,1}²` is partially proper for the identity locus `profLocus`.
The lifting clause is trivial there: `ι = 𝟙`, so `c = a`. -/
theorem isPartiallyProper_diag : profLocus.IsPartiallyProper (yoneda.map diag) :=
  NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Morphism.isPartiallyProper_diag

end AlgebraicGeometry.Perfectoid.PerfdData.Prof

namespace AlgebraicGeometry.Perfectoid.PerfdData

open CategoryTheory

/-- Unfolding of the `obj` field (rfl). By our analogy, not printed in the source, X°
plays the role of Spa(K, 𝒪_K) inside Spa(K, K⁺) (the diagram Spa(K, 𝒪_K) → Spa(K, K⁺) is printed
in Propositions 17.4.4 and 17.4.6, not in Definition 17.4.7). An analogy only.
The first theorem is `powerBoundedLocus_obj_eq`. -/
theorem sierpLocus_obj (A : Set Prop) : sierpLocus.obj A = A ∩ {True} := rfl

/-- On `X = Prop`, the Sierpiński locus `X°` is not `X`. This holds of every
`L : sierp.PowerBoundedLocus` (`powerBoundedLocus_obj_eq`); the separation from the identity
family is `not_exists_powerBoundedLocus_id`. -/
theorem sierpLocus_obj_univ_ne : sierpLocus.obj Set.univ ≠ Set.univ := fun h => by
  have hF : False ∈ sierpLocus.obj Set.univ := by
    rw [h]
    exact Set.mem_univ False
  exact cast (Set.mem_singleton_iff.1 hF.2).symm trivial

/-- Instance of Corollary 17.4.8 (1) at the non-example `h_{True} → h_Prop`: it is neither
proper nor partially proper, since the specialisation `True ⤳ False` does not lift. Both sides
are refuted separately (`not_isProper_true`, `not_isPartiallyProper_true`); this is not a test
at an inhabitant of either side.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Corollary 17.4.8 (1), printed
page 157, pdf page 167. The corollary states that a map is proper exactly when it is partially
proper and quasicompact.
-/
theorem isProper_iff_true :
    sierp.IsProper (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) ↔
      sierpLocus.IsPartiallyProper (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) ∧
        sierp.IsQuasiCompactMap (yoneda.map (homOfLE (Set.subset_univ ({True} : Set Prop)))) :=
  ⟨fun h => absurd h not_isProper_true, fun h => absurd h.1 not_isPartiallyProper_true⟩

open Opposite

/-- The presheaf `A ↦ (A ∩ {True} → Fin 2)` of the Sierpiński site, with restriction of functions:
its sections over `A` depend only on the open part `A ∩ {True}`. -/
def sierpSec : (Set Prop)ᵒᵖ ⥤ Type where
  obj A := ↥(A.unop ∩ {True}) → Fin 2
  map h := TypeCat.ofHom fun s p =>
    s (Set.inclusion (Set.inter_subset_inter_left _ (leOfHom h.unop)) p)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map `sierpSec → h_Prop` (one section of `h_Prop` over every `A`). -/
def sierpSecMap : sierpSec ⟶ yoneda.obj (Set.univ : Set Prop) where
  app A := TypeCat.ofHom fun _ => homOfLE (Set.subset_univ A.unop)
  naturality _ _ _ := rfl

/-- Every set of sections of `sierpSec` is finite. -/
theorem finite_sierpSec_obj (T : (Set Prop)ᵒᵖ) : Finite (sierpSec.obj T) :=
  inferInstanceAs (Finite (↥(T.unop ∩ {True}) → Fin 2))

/-- On the Sierpiński site, a map `f : G → F` out of a presheaf with finite sections is partially
proper for the locus `X° = X ∩ {True}` when `G` does not see the difference between `X°` and `X`
(restriction along `X° → X` is bijective on `G` and injective on `F`).
This follows a remark of the source, not a theorem there: Scholze–Weinstein, *Berkeley lectures
on p-adic geometry*, before Definition 17.4.7, printed page 156, pdf page 166, where partial
properness is discussed.
-/
theorem isPartiallyProper_of_bijective {G F : (Set Prop)ᵒᵖ ⥤ Type} (f : G ⟶ F)
    [∀ T, Finite (G.obj T)] (hG : ∀ X, Function.Bijective (G.map (sierpLocus.ι X).op))
    (hF : ∀ X, Function.Injective (F.map (sierpLocus.ι X).op)) :
    sierpLocus.IsPartiallyProper f := by
  refine ⟨sierp_isQuasiCompactMap _, fun X _ a b hab => ?_⟩
  obtain ⟨c, hc⟩ := (hG X).2 a
  refine ⟨c, ⟨hc, hF X ?_⟩, fun c' hc' => (hG X).1 (hc'.1.trans hc.symm)⟩
  rw [← NatTrans.naturality_apply, hc]
  exact hab

/-- Identification: restriction `sierpSec(X) → sierpSec(X°)` along the Sierpiński locus
`X° = X ∩ {True} → X` is a bijection: the sections do not depend on the points off `X°`. -/
theorem bijective_sierpSec_map_ι (X : Set Prop) :
    Function.Bijective (sierpSec.map (sierpLocus.ι X).op) := by
  refine ⟨fun s t h => ?_, fun a => ⟨show ↥(X ∩ {True}) → Fin 2 from
    fun p => (show ↥((X ∩ {True}) ∩ {True}) → Fin 2 from a) ⟨p.1, p.2, p.2.2⟩, rfl⟩⟩
  change ↥(X ∩ {True}) → Fin 2 at s t
  funext p
  exact congrFun (show (fun q : ↥((X ∩ {True}) ∩ {True}) => s (Set.inclusion
    (Set.inter_subset_inter_left _ Set.inter_subset_left) q)) = fun q => t (Set.inclusion
    (Set.inter_subset_inter_left _ Set.inter_subset_left) q) from h) ⟨p.1, p.2, p.2.2⟩

/-- The map `sierpSec → h_Prop` is partially proper for the Sierpiński locus: a section over
`X° = X ∩ {True}` extends uniquely to `X`, by restriction of functions and not by thinness;
`f c = b` is by thinness of `h_Prop`; `sierpSec` is not proved a v-sheaf. -/
theorem isPartiallyProper_sierpSec : sierpLocus.IsPartiallyProper sierpSecMap :=
  have := finite_sierpSec_obj
  isPartiallyProper_of_bijective sierpSecMap bijective_sierpSec_map_ι
    fun X _ _ _ => Subsingleton.elim (α := X ⟶ Set.univ) _ _

/-- Separation from the closed point `h_{False} → h_Prop`: at `X = Prop`, `sierpSec` has two
distinct sections over `X° = {True}`, while `h_{False}` has
none there, so the closed point meets no square at `X = Prop`. -/
theorem sierpSec_separates :
    Nontrivial (sierpSec.obj (op (sierpLocus.obj Set.univ))) ∧
      IsEmpty ((yoneda.obj ({False} : Set Prop)).obj (op (sierpLocus.obj Set.univ))) := by
  refine ⟨⟨show ↥((Set.univ ∩ {True}) ∩ {True}) → Fin 2 from fun _ => 0,
    show ↥((Set.univ ∩ {True}) ∩ {True}) → Fin 2 from fun _ => 1,
    fun h => absurd (congrFun h ⟨True, ⟨trivial, rfl⟩, rfl⟩) (by decide)⟩, ⟨fun h => ?_⟩⟩
  have : True ∈ ({False} : Set Prop) :=
    leOfHom (show (Set.univ : Set Prop) ∩ {True} ⟶ {False} from h) ⟨Set.mem_univ True, rfl⟩
  exact cast (Set.mem_singleton_iff.1 this) trivial

/-- `sierpSec → h_Prop` is not injective on sections over `Prop`, so it is not a subobject of
`h_Prop` (unlike every map of representables of the Sierpiński site). -/
theorem not_injective_sierpSecMap :
    ¬ Function.Injective (sierpSecMap.app (op (Set.univ : Set Prop))) := fun h => by
  have := congrFun (h (a₁ := show ↥(Set.univ ∩ {True}) → Fin 2 from fun _ => 0)
    (a₂ := show ↥(Set.univ ∩ {True}) → Fin 2 from fun _ => 1)
    (Subsingleton.elim (α := (Set.univ : Set Prop) ⟶ Set.univ) _ _)) ⟨True, trivial, rfl⟩
  exact absurd this (by decide)

end AlgebraicGeometry.Perfectoid.PerfdData

