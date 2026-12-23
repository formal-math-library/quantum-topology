import Canon.AlgebraicGeometry.Perverse.Equivariant
import Canon.Lemmas.ComplementaryLemmas.EquivariantDerived.TopologicalGroup
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Topology.Category.TopCat.GrothendieckTopology

/-!
# Principal bundles over a site

A map `q : E → B` with a section that identifies the whole of `E` with `T × B` is a principal
bundle in the sense of `IsPrincipal` for every topology. For a subcanonical topology the group
acts freely on the total space of a principal bundle, and the bundle is a torsor: two points over
the same point of the base differ by a unique element of the group. The base is the quotient of the
total space by the group.

For topological spaces with the open coverings and a topological group `G`, the bundles of
`IsPrincipal` are those of `IsPrincipalBundle`, and `(t, e) ↦ (t·e, e)` is an embedding of
`T × E` into `E × E`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj

namespace ComplementaryLemmas.EquivariantDerived

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C}
  {T E B : C} [GrpObj T] [ModObj T E] {q : E ⟶ B}

/-- The translate `t·e` of a point `e : Z → E` by `t : Z → T`. -/
def act {Z : C} (t : Z ⟶ T) (e : Z ⟶ E) : Z ⟶ E := lift t e ≫ γ[T, E]

/-- Restriction of a translate along `f : W → Z`. -/
theorem comp_act {W Z : C} (f : W ⟶ Z) (t : Z ⟶ T) (e : Z ⟶ E) :
    f ≫ act t e = act (f ≫ t) (f ≫ e) := by
  rw [act, act, ← Category.assoc, comp_lift]

/-- The translate by a product is the translate of the translate. -/
theorem mul_act {Z : C} (t t' : Z ⟶ T) (e : Z ⟶ E) : act (t * t') e = act t (act t' e) := by
  have h1 : lift (t * t') e = lift (lift t t') e ≫ μ[T] ▷ E :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [Hom.mul_def]) (by simp)
  have h2 : lift (lift t t') e ≫ (α_ T T E).hom ≫ T ◁ γ[T, E] = lift t (act t' e) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [act])
  rw [act, h1, Category.assoc, ModObj.mul_smul_self T E, reassoc_of% h2]
  rfl

/-- The square formed by `u : U → B` and the projections of `T × U` and `T × B` is a pullback. -/
theorem isPullback_whiskerLeft_snd (T : C) {U B : C} (u : U ⟶ B) :
    IsPullback (T ◁ u) (snd T U) (snd T B) u where
  w := by simp
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst T B) s.snd)
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [s.condition]))
    (fun s => by simp)
    (fun s m h1 h2 => CartesianMonoidalCategory.hom_ext _ _ (by simp [← h1]) (by simp [h2]))⟩

/-- A map `q : E → B` with a section `s` such that `(t, b) ↦ t·s(b)` identifies `T × B` with `E`
is a principal bundle for every topology: the trivial one. -/
theorem isPrincipal_of_section (J : GrothendieckTopology C) (s : B ⟶ E)
    (h : IsPullback (T ◁ s ≫ γ[T, E]) (snd T B) q (𝟙 B)) : IsPrincipal J T q :=
  ⟨⊤, J.top_mem B, fun U u _ => ⟨u ≫ s, by
    have h1 := (isPullback_whiskerLeft_snd T u).paste_horiz h
    simpa using h1⟩⟩

section Chart

variable {W : C} {s : W ⟶ E} {u : W ⟶ B} (hs : IsPullback (T ◁ s ≫ γ[T, E]) (snd T W) q u)

include hs

/-- The translates of the section of a chart lie over the chart. -/
theorem act_comp (t : W ⟶ T) : act t s ≫ q = u := by
  have h1 : lift t (𝟙 W) ≫ T ◁ s = lift t s :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h2 := congrArg (lift t (𝟙 W) ≫ ·) hs.w
  simpa [act, reassoc_of% h1] using h2

/-- The translates of the section of a chart by different elements of the group are different. -/
theorem act_injective {t t' : W ⟶ T} (h : act t s = act t' s) : t = t' := by
  have h1 (t : W ⟶ T) : lift t (𝟙 W) ≫ T ◁ s = lift t s :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h2 : lift t (𝟙 W) = lift t' (𝟙 W) := hs.hom_ext
    (by rw [reassoc_of% h1 t, reassoc_of% h1 t']; exact h) (by simp)
  simpa using congrArg (· ≫ fst T W) h2

/-- Every point over a chart is a translate of the section. -/
theorem exists_act_eq (p : W ⟶ E) (hp : p ≫ q = u) : ∃ t : W ⟶ T, act t s = p := by
  refine ⟨hs.lift p (𝟙 W) (by simpa) ≫ fst T W, ?_⟩
  have h1 : lift (hs.lift p (𝟙 W) (by simpa) ≫ fst T W) s = hs.lift p (𝟙 W) (by simpa) ≫ T ◁ s :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [act, h1, Category.assoc]
  exact hs.lift_fst _ _ _

end Chart

variable [J.Subcanonical] (h : IsPrincipal J T q)

include h

/-- The group acts freely on the points of the total space of a principal bundle. -/
theorem IsPrincipal.eq_of_act_eq {Z : C} {t t' : Z ⟶ T} {e : Z ⟶ E} (hte : act t e = act t' e) :
    t = t' := by
  obtain ⟨S, hS, hloc⟩ := h
  have hsep := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj T)).isSeparated _ (J.pullback_stable (e ≫ q) hS)
  refine hsep.ext fun W f hf => ?_
  obtain ⟨s, hs⟩ := hloc _ hf
  obtain ⟨g, hg⟩ := exists_act_eq hs (f ≫ e) (by simp)
  refine mul_right_cancel (b := g) (act_injective hs ?_)
  change act ((f ≫ t) * g) s = act ((f ≫ t') * g) s
  rw [mul_act, mul_act, hg, ← comp_act, ← comp_act, hte]

/-- The projection of a principal bundle is invariant under the group. -/
theorem IsPrincipal.act_comp {Z : C} (t : Z ⟶ T) (e : Z ⟶ E) : act t e ≫ q = e ≫ q := by
  obtain ⟨S, hS, hloc⟩ := h
  have hsep := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj B)).isSeparated _ (J.pullback_stable (e ≫ q) hS)
  refine hsep.ext fun W f hf => ?_
  obtain ⟨s, hs⟩ := hloc _ hf
  obtain ⟨g, hg⟩ := exists_act_eq hs (f ≫ e) (by simp)
  change f ≫ act t e ≫ q = f ≫ e ≫ q
  rw [← Category.assoc, comp_act, ← hg, ← mul_act]
  exact EquivariantDerived.act_comp hs _

/-- Two points of a principal bundle over the same point of the base differ by the group. -/
theorem IsPrincipal.exists_act_eq {Z : C} (a b : Z ⟶ E) (hab : a ≫ q = b ≫ q) :
    ∃ t : Z ⟶ T, act t b = a := by
  have hfree {Z : C} {t t' : Z ⟶ T} {e : Z ⟶ E} (hte : act t e = act t' e) : t = t' :=
    h.eq_of_act_eq hte
  obtain ⟨S, hS, hloc⟩ := h
  have hS' := J.pullback_stable (a ≫ q) hS
  have hex : ∀ (W : C) (f : W ⟶ Z), Sieve.pullback (a ≫ q) S f →
      ∃ t : W ⟶ T, act t (f ≫ b) = f ≫ a := by
    intro W f hf
    obtain ⟨s, hs⟩ := hloc _ hf
    obtain ⟨g, hg⟩ := EquivariantDerived.exists_act_eq hs (f ≫ a) (by simp)
    obtain ⟨g', hg'⟩ := EquivariantDerived.exists_act_eq hs (f ≫ b) (by simp [hab])
    exact ⟨g * g'⁻¹, by rw [← hg', ← mul_act, inv_mul_cancel_right, hg]⟩
  choose x hx using hex
  let y : Presieve.FamilyOfElements (yoneda.obj T) (Sieve.pullback (a ≫ q) S).arrows :=
    fun W f hf => x W f hf
  obtain ⟨t, ht, -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj T) _ hS' y (fun {W₁ W₂ V} g₁ g₂ f₁ f₂ h₁ h₂ h12 => by
      change g₁ ≫ x _ f₁ h₁ = g₂ ≫ x _ f₂ h₂
      refine hfree (e := g₁ ≫ f₁ ≫ b) ?_
      rw [← comp_act, hx, reassoc_of% h12, reassoc_of% h12, ← comp_act, hx])
  refine ⟨t, ?_⟩
  have hsep := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj E)).isSeparated _ hS'
  refine hsep.ext fun W f hf => ?_
  change f ≫ act t b = f ≫ a
  rw [comp_act, ← hx W f hf]
  exact congrArg (act · _) (ht f hf)

/-- A principal bundle is a torsor: `(t, e) ↦ (t·e, e)` identifies `T × E` with the pullback of
`q` along itself. -/
theorem IsPrincipal.isPullback : IsPullback γ[T, E] (snd T E) q q := by
  have h0 {Z : C} (m : Z ⟶ T ⊗ E) : m ≫ γ[T, E] = act (m ≫ fst T E) (m ≫ snd T E) := by
    rw [act, ← comp_lift, lift_fst_snd, Category.comp_id]
  have hw : γ[T, E] ≫ q = snd T E ≫ q := by
    have h1 := h0 (𝟙 (T ⊗ E))
    simp only [Category.id_comp] at h1
    rw [h1, h.act_comp]
  choose t ht using fun c : PullbackCone q q => h.exists_act_eq c.fst c.snd c.condition
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => lift (t c) c.snd) (fun c => ?_) (fun c => ?_)
    (fun c m h1 h2 => ?_)⟩⟩
  · exact ht c
  · simp
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simpa using h2)
    rw [lift_fst]
    refine h.eq_of_act_eq (e := c.snd) ?_
    rw [ht, ← h1, h0, h2]

/-- A map from the total space of a principal bundle that is invariant under the group comes from a
unique map of the base: the base is the quotient of the total space by the group. -/
theorem IsPrincipal.existsUnique_desc {Z : C} (f : E ⟶ Z) (hf : γ[T, E] ≫ f = snd T E ≫ f) :
    ∃! b : B ⟶ Z, q ≫ b = f := by
  have hinv {W : C} (t : W ⟶ T) (e : W ⟶ E) : act t e ≫ f = e ≫ f := by
    rw [act, Category.assoc, hf, lift_snd_assoc]
  have hq {W : C} (a b : W ⟶ E) (hab : a ≫ q = b ≫ q) : a ≫ f = b ≫ f := by
    obtain ⟨t, rfl⟩ := h.exists_act_eq a b hab
    exact hinv t b
  obtain ⟨S, hS, hloc⟩ := h
  have hsec : ∀ (W : C) (u : W ⟶ B), S u → ∃ s : W ⟶ E, s ≫ q = u := by
    intro W u hu
    obtain ⟨s, hs⟩ := hloc u hu
    exact ⟨act 1 s, EquivariantDerived.act_comp hs 1⟩
  choose s hs using hsec
  obtain ⟨b, hb, -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj Z) S hS (fun W u hu => s W u hu ≫ f) (fun {W₁ W₂ V} g₁ g₂ u₁ u₂ h₁ h₂ h12 => by
      change g₁ ≫ s _ u₁ h₁ ≫ f = g₂ ≫ s _ u₂ h₂ ≫ f
      rw [← Category.assoc, ← Category.assoc]
      exact hq _ _ (by rw [Category.assoc, Category.assoc, hs, hs, h12]))
  have hsep := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj Z))
  refine ⟨b, ?_, fun b' hb' => ?_⟩
  · refine (hsep.isSeparated _ (J.pullback_stable q hS)).ext fun W g hg => ?_
    change g ≫ q ≫ b = g ≫ f
    have h1 : (g ≫ q) ≫ b = s _ _ hg ≫ f := hb _ hg
    rw [← Category.assoc, h1]
    exact hq _ _ (hs _ _ hg)
  · refine (hsep.isSeparated _ hS).ext fun W u hu => ?_
    change u ≫ b' = u ≫ b
    have h1 : u ≫ b = s _ _ hu ≫ f := hb _ hu
    rw [h1, ← hb', ← Category.assoc, hs]

end General

section TopologicalSpaces

open Topology

/-- For a torsor of topological spaces, `(t, e) ↦ (t·e, e)` is an embedding of `T × E` into
`E × E`: the element of the group that carries one point of a fibre to another depends continuously
on the two points. -/
theorem isEmbedding_shear {T E B : TopCat.{u}} [GrpObj T] [ModObj T E] {q : E ⟶ B}
    (h : IsPullback γ[T, E] (snd T E) q q) : IsEmbedding (lift γ[T, E] (snd T E)) := by
  let f : T ⊗ E ⟶ E ⊗ E := lift γ[T, E] (snd T E)
  let R : TopCat.{u} := TopCat.of (Set.range f)
  let i : R ⟶ E ⊗ E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let g : T ⊗ E ⟶ R := TopCat.ofHom ⟨Set.rangeFactorization f, f.hom.continuous.rangeFactorization⟩
  have hi : (i ≫ fst E E) ≫ q = (i ≫ snd E E) ≫ q := by
    ext ⟨_, p, rfl⟩
    exact congrArg (fun k : T ⊗ E ⟶ B => k p) h.w
  have hg : g ≫ h.lift _ _ hi = 𝟙 (T ⊗ E) := h.hom_ext
    (by rw [Category.assoc, h.lift_fst]; rfl) (by rw [Category.assoc, h.lift_snd]; rfl)
  have h1 : IsEmbedding g := .of_leftInverse (f := h.lift _ _ hi)
    (fun p => congrArg (fun k : T ⊗ E ⟶ T ⊗ E => k p) hg) (h.lift _ _ hi).hom.continuous
    g.hom.continuous
  exact IsEmbedding.subtypeVal.comp h1

attribute [local instance] grpObjTop modObjTop

variable {G P X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] [ContinuousSMul G P]

/-- A principal bundle of topological spaces is one over the site of open coverings. -/
theorem isPrincipal_of_isPrincipalBundle {π : C(P, X)} (h : IsPrincipalBundle G π) :
    IsPrincipal TopCat.grothendieckTopology (TopCat.of G) (TopCat.ofHom π) := by
  choose e hx he using fun x : X => h.exists_leftChart x
  let U (x : X) : TopCat.{u} := TopCat.of (e x).baseSet
  let i (x : X) : U x ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let s (x : X) : U x ⟶ TopCat.of P := TopCat.ofHom
    ⟨fun b => (e x).toOpenPartialHomeomorph.symm (b.1, 1),
      continuousOn_iff_continuous_domRestrict.mp (e x).continuousOn_symm_prodMk_left⟩
  have hs (x : X) : IsPullback (TopCat.of G ◁ s x ≫ γ[TopCat.of G, TopCat.of P])
      (snd (TopCat.of G) (U x)) (TopCat.ofHom π) (i x) := by
    have hsx (b : (e x).baseSet) : e x (s x b) = (b.1, 1) := (e x).apply_symm_apply' b.2
    have hsrc (b : (e x).baseSet) : (s x b : P) ∈ (e x).source :=
      (e x).map_target ((e x).mem_target.mpr b.2)
    have hact (g : G) (b : (e x).baseSet) : e x (g • (s x b : P)) = (b.1, g) := by
      rw [(he x _ (hsrc b) g).2, hsx]
      simp
    have hfst (c : PullbackCone (TopCat.ofHom π) (i x)) (z : c.pt) :
        π (c.fst z) = (c.snd z : (e x).baseSet).1 :=
      congrArg (fun k : c.pt ⟶ TopCat.of X => k z) c.condition
    have hmem (c : PullbackCone (TopCat.ofHom π) (i x)) (z : c.pt) :
        (c.fst z : P) ∈ (e x).source := by
      rw [(e x).mem_source, hfst c z]
      exact (c.snd z : (e x).baseSet).2
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => TopCat.ofHom
      ⟨fun z => ((e x (c.fst z)).2, c.snd z), ?_⟩) (fun c => ?_) (fun c => ?_)
      (fun c m h1 h2 => ?_)⟩⟩
    · ext p
      change π ((p.1 : G) • (s x p.2 : P)) = (p.2 : (e x).baseSet).1
      rw [h.map_smul, ← (e x).coe_fst (hsrc p.2), hsx]
    · have hc : Continuous fun z : c.pt => e x (c.fst z) :=
        (e x).continuousOn_toFun.comp_continuous c.fst.hom.continuous (hmem c)
      exact (continuous_snd.comp hc).prodMk c.snd.hom.continuous
    · ext z
      change (e x (c.fst z)).2 • (s x (c.snd z) : P) = c.fst z
      refine (e x).injOn (he x _ (hsrc _) _).1 (hmem c z) ?_
      exact (hact _ _).trans (Prod.ext ((hfst c z).symm.trans ((e x).coe_fst (hmem c z)).symm) rfl)
    · ext z
      rfl
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ h2
      ext z
      have h3 : (m z).1 • (s x (m z).2 : P) = c.fst z :=
        congrArg (fun k : c.pt ⟶ TopCat.of P => k z) h1
      exact (congrArg Prod.snd (hact _ _)).symm.trans (congrArg (fun p => (e x p).2) h3)
  refine ⟨Sieve.generate (Presieve.ofArrows U i), ?_, ?_⟩
  · refine Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩
    · simp only [Presieve.map_ofArrows, Precoverage.mem_comap_iff,
        Types.ofArrows_mem_jointlySurjectivePrecoverage_iff]
      exact fun x => ⟨x, ⟨x, hx x⟩, rfl⟩
    · simp only [MorphismProperty.ofArrows_mem_precoverage, TopCat.isOpenEmbedding_iff]
      exact fun x => (e x).open_baseSet.isOpenEmbedding_subtypeVal
  · rintro V v ⟨W, w, _, ⟨x⟩, rfl⟩
    refine ⟨w ≫ s x, ?_⟩
    have h1 := (isPullback_whiskerLeft_snd (TopCat.of G) w).paste_horiz (hs x)
    simpa using h1

open Classical in
/-- A section over an open embedding whose translates give all of the bundle there defines a local
trivialisation that carries the action to left multiplication. -/
theorem exists_chart_of_isPullback {π : C(P, X)} {U : TopCat.{u}} (u : U ⟶ TopCat.of X)
    (hu : IsOpenEmbedding u) (s : U ⟶ TopCat.of P)
    (hs : IsPullback (TopCat.of G ◁ s ≫ γ[TopCat.of G, TopCat.of P]) (snd (TopCat.of G) U)
      (TopCat.ofHom π) u) (y₀ : U) :
    ∃ e : Bundle.Trivialization G π, u y₀ ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) := by
  let V : Set P := π ⁻¹' Set.range u
  let H : Set.range u ≃ₜ U := hu.isEmbedding.toHomeomorph.symm
  have hH (b : Set.range u) : u (H b) = b.1 :=
    congrArg Subtype.val (hu.isEmbedding.toHomeomorph.apply_symm_apply b)
  have hπ (g : G) (y : U) : π (g • (s y : P)) = u y :=
    congrArg (fun k : TopCat.of G ⊗ U ⟶ TopCat.of X => k (show G × U from (g, y))) hs.w
  have hinj (g g' : G) (y : U) (hg : g • (s y : P) = g' • (s y : P)) : g = g' := by
    let c (k : G) : TopCat.of PUnit.{u + 1} ⟶ TopCat.of G ⊗ U :=
      TopCat.ofHom ⟨fun _ => (show G × U from (k, y)), continuous_const⟩
    have h1 : c g = c g' := hs.hom_ext (by ext; exact hg) (by ext; rfl)
    exact congrArg (fun k : TopCat.of PUnit.{u + 1} ⟶ TopCat.of G ⊗ U => (k PUnit.unit).1) h1
  let l : TopCat.of V ⟶ TopCat.of G ⊗ U := hs.lift
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun p : V => H ⟨π p.1, p.2⟩, by fun_prop⟩)
    (by ext p; exact (hH ⟨π p.1, p.2⟩).symm)
  have hl1 (p : V) : (l p).1 • (s (l p).2 : P) = p.1 :=
    congrArg (fun k : TopCat.of V ⟶ TopCat.of P => k p) (hs.lift_fst _ _ _)
  have hl2 (p : V) : (l p).2 = H ⟨π p.1, p.2⟩ :=
    congrArg (fun k : TopCat.of V ⟶ U => k p) (hs.lift_snd _ _ _)
  have hlg (p : V) (g : G) (y : U) (hp : g • (s y : P) = p.1) : (l p).1 = g := by
    have hy : (l p).2 = y := by
      refine hu.injective ?_
      rw [hl2, hH]
      exact (congrArg π hp).symm.trans (hπ g y)
    refine hinj _ _ y ?_
    rw [hp, ← hl1, hy]
  let e : Bundle.Trivialization G π :=
    { toFun := fun p => (π p, if h : π p ∈ Set.range u then (l ⟨p, h⟩).1 else 1)
      invFun := fun b => if h : b.1 ∈ Set.range u then b.2 • (s (H ⟨b.1, h⟩) : P) else s y₀
      source := V
      target := Set.range u ×ˢ Set.univ
      map_source' := fun p hp => ⟨hp, trivial⟩
      map_target' := fun b hb => by
        rw [dif_pos hb.1]
        exact ⟨_, (hπ _ _).symm⟩
      left_inv' := fun p hp => by
        have hp' : π p ∈ Set.range u := hp
        simp only [dif_pos hp']
        rw [← hl2 ⟨p, hp'⟩, hl1]
      right_inv' := fun b hb => by
        have h1 : π (b.2 • (s (H ⟨b.1, hb.1⟩) : P)) = b.1 := (hπ _ _).trans (hH _)
        rw [dif_pos hb.1]
        refine Prod.ext h1 ?_
        have h2 : π (b.2 • (s (H ⟨b.1, hb.1⟩) : P)) ∈ Set.range u := by rw [h1]; exact hb.1
        exact (dif_pos h2).trans (hlg _ _ _ rfl)
      open_source := hu.isOpen_range.preimage π.continuous
      open_target := hu.isOpen_range.prod isOpen_univ
      continuousOn_toFun := by
        refine π.continuous.continuousOn.prodMk ?_
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_fst.comp l.hom.continuous).congr fun p => ?_
        exact (dif_pos (c := π p.1 ∈ Set.range u) (t := fun h => (l ⟨p.1, h⟩).1) p.2).symm
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun b : (Set.range u ×ˢ (Set.univ : Set G)) =>
            b.1.2 • (s (H ⟨b.1.1, b.2.1⟩) : P) :=
          (continuous_snd.comp continuous_subtype_val).smul
            (s.hom.continuous.comp (H.continuous.comp (by fun_prop)))
        exact h1.congr fun b => (dif_pos (c := b.1.1 ∈ Set.range u)
          (t := fun h => b.1.2 • (s (H ⟨b.1.1, h⟩) : P)) b.2.1).symm
      baseSet := Set.range u
      open_baseSet := hu.isOpen_range
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  refine ⟨e, ⟨y₀, rfl⟩, fun p hp g => ?_⟩
  have hp' : π p ∈ Set.range u := hp
  have h1 : g • p = (g * (l ⟨p, hp'⟩).1) • (s (l ⟨p, hp'⟩).2 : P) := by rw [mul_smul, hl1]
  have h2 : π (g • p) = π p := by rw [h1, hπ, hl2, hH]
  have h3 : π (g • p) ∈ Set.range u := h2 ▸ hp'
  refine ⟨h3, Prod.ext h2 ?_⟩
  exact (dif_pos h3).trans ((hlg ⟨g • p, h3⟩ _ _ h1.symm).trans (congrArg (g * ·)
    (dif_pos (c := π p ∈ Set.range u) (t := fun h => (l ⟨p, h⟩).1) (e := fun _ => 1) hp').symm))

/-- A principal bundle over the site of open coverings is a principal bundle of topological
spaces. -/
theorem isPrincipalBundle_of_isPrincipal {π : C(P, X)}
    (h : IsPrincipal TopCat.grothendieckTopology (TopCat.of G) (TopCat.ofHom π)) :
    IsPrincipalBundle G π := by
  obtain ⟨S, hS, hloc⟩ := h
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨R, hR, hRS⟩ := hS
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  refine IsPrincipalBundle.of_leftChart fun x => ?_
  obtain ⟨i, y₀, hy₀⟩ := TopCat.exists_mem_zeroHypercover_range E x
  have hu := TopCat.isOpenEmbedding_f_zeroHypercover E i
  obtain ⟨s, hs⟩ := hloc (E.f i) (hRS _ _ ⟨i⟩)
  exact hy₀ ▸ exists_chart_of_isPullback (E.f i) hu s hs y₀

/-- For topological spaces with the open coverings, the principal bundles over the site are the
principal bundles of `IsPrincipalBundle`. -/
theorem isPrincipal_iff_isPrincipalBundle {π : C(P, X)} :
    IsPrincipal TopCat.grothendieckTopology (TopCat.of G) (TopCat.ofHom π) ↔
      IsPrincipalBundle G π :=
  ⟨isPrincipalBundle_of_isPrincipal, isPrincipal_of_isPrincipalBundle⟩

end TopologicalSpaces

end ComplementaryLemmas.EquivariantDerived
