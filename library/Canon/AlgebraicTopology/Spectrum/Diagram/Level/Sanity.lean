import Canon.AlgebraicTopology.Spectrum.Diagram.Cone.Sanity
import Canon.AlgebraicTopology.Spectrum.Diagram.Level
import Canon.Lemmas.AlgebraicTopology.DiagramSpaceExamples
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

universe w u u₁ v₁

open CategoryTheory Limits MorphismProperty unitInterval

namespace HomotopicalAlgebra.DiagramSpace

/-- The identity of a space is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_id (X : TopCat.{u}) :
    TopCat.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩, fun n x => ⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩⟩
  · induction a
    induction b
    exact hab
  · induction a
    rfl
  · revert hab
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl

/-- The identity of a space is a Serre fibration. -/
theorem isSerreFibration_id (X : TopCat.{u}) : TopCat.IsSerreFibration (𝟙 X) :=
  fun _ _ H hH => ⟨H, fun c => hH c, rfl⟩

/-- The map `∅ → ∗`. -/
def emptyToPoint : TopCat.of Empty ⟶ TopCat.of Unit :=
  TopCat.ofHom (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ : C(Empty, Unit))

/-- The inclusion `∗ → I` of the endpoint `0`. -/
def pointToInterval : TopCat.of Unit ⟶ TopCat.of I :=
  TopCat.ofHom (ContinuousMap.const _ 0)

/-- `∅ → ∗` is not a weak homotopy equivalence: it is not surjective on `π₀`. -/
theorem not_weakHomotopyEquivalences_emptyToPoint :
    ¬ TopCat.weakHomotopyEquivalences emptyToPoint := fun h =>
  (h.1.2 (ZerothHomotopy.mk ())).elim fun a _ =>
    (ZerothHomotopy.mk_surjective a).elim fun x _ => Empty.elim x

/-- `∅ → ∗` is a Serre fibration: there is no map `Iⁿ → ∅`. -/
theorem isSerreFibration_emptyToPoint : TopCat.IsSerreFibration emptyToPoint :=
  fun _ g _ _ => Empty.elim (g fun _ => 0)

/-- An acyclic Serre fibration is surjective: lift a path from `p a` to `y`, where `a` lies in
the path component over that of `y`. -/
theorem surjective_of_acyclic {A B : TopCat.{u}} (p : A ⟶ B)
    (hw : TopCat.weakHomotopyEquivalences p) (hs : TopCat.IsSerreFibration p) :
    Function.Surjective p.hom := by
  intro y
  obtain ⟨a, ha⟩ := hw.1.2 (ZerothHomotopy.mk y)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  have ha' : ZerothHomotopy.mk (p.hom x) = ZerothHomotopy.mk y := ha
  obtain ⟨γ⟩ : Joined (p.hom x) y := Quotient.exact ha'
  obtain ⟨G, -, hG⟩ := hs 0 (ContinuousMap.const _ x) (γ.toContinuousMap.comp ContinuousMap.snd)
    fun _ => γ.source
  exact ⟨G (fun i => i.elim0, 1), (congrArg (fun F => F (fun i => i.elim0, 1)) hG).trans γ.target⟩

/-- One level: `E = TopCat`, `ev = 𝟭`. -/
abbrev idLevels : PUnit.{1} → TopCat.{0} ⥤ TopCat.{0} := fun _ => 𝟭 _

/-- The identity of any `D`-space is a level equivalence and a level fibration. Catches
`∃ d` for `∀ d` (fails for `D = ∅`) and a level class that is not closed under identities.
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem id_mem_levelEquivalences_levelFibrations {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) (X : E) : levelEquivalences ev (𝟙 X) ∧ levelFibrations ev (𝟙 X) :=
  ⟨fun d => by rw [CategoryTheory.Functor.map_id]; exact weakHomotopyEquivalences_id _,
    fun d => by rw [CategoryTheory.Functor.map_id]; exact isSerreFibration_id _⟩

/-- `∅ → ∗` is a level fibration but not a level equivalence (unbased `π₀` condition). Catches
level fibrations read as weak equivalences and a weak equivalence without the `π₀` condition.
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem emptyToPoint_levelFibration_not_levelEquivalence :
    levelFibrations idLevels emptyToPoint ∧ ¬ levelEquivalences idLevels emptyToPoint :=
  ⟨fun _ => isSerreFibration_emptyToPoint,
    fun h => not_weakHomotopyEquivalences_emptyToPoint (h ())⟩

/-- Non-instance: the endpoint inclusion `∗ → I` is not a level fibration (`id_I` does not
lift). Catches a fibration class that contains every map or every weak equivalence.
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem not_levelFibrations_pointToInterval : ¬ levelFibrations idLevels pointToInterval := by
  intro h
  obtain ⟨G, -, hG⟩ := h () 0 (ContinuousMap.const _ ()) ContinuousMap.snd fun _ => rfl
  have h1 := congrArg (fun F => F (fun i => i.elim0, 1)) hG
  have h2 : (0 : I) = 1 := h1
  exact absurd (congrArg Subtype.val h2) (by norm_num)

/-- Degenerate case: for `D = ∅` every map is a level acyclic fibration. Catches `∃ d` for
`∀ d` in either level class.
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem levelAcyclicFibrations_of_isEmpty {E : Type u₁} [Category.{v₁} E] {D : Type w}
    [IsEmpty D] (ev : D → E ⥤ TopCat.{u}) : levelAcyclicFibrations ev = ⊤ := by
  ext X Y f
  exact ⟨fun _ => trivial, fun _ => (inf_iff _ _ _).2 ⟨isEmptyElim, isEmptyElim⟩⟩

/-- The q-cofibrations, defined as projective cofibrations, are exactly the maps with the left
lifting property against the level acyclic fibrations (Definition 6.1(iv) as stated). This catches
a definition of level acyclic fibrations that is missing a condition.
Catalogue: ht-def-cofibration-model-category-2. -/
theorem qCofibrations_eq_llp_levelAcyclicFibrations {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) : qCofibrations ev = (levelAcyclicFibrations ev).llp := by
  ext X Y f
  refine ⟨fun h A B p hp => h _ ?_, fun h A B p hp => h _ ?_⟩ <;>
    obtain ⟨h₁, h₂⟩ := (inf_iff _ _ _).1 hp <;> exact (inf_iff _ _ _).2 ⟨h₂, h₁⟩

/-- `∅ → ∗` is a q-cofibration: acyclic Serre fibrations are surjective. Catches the lifting
taken against level fibrations (acyclicity dropped) or on the wrong side.
Catalogue: ht-def-cofibration-model-category-2. -/
theorem emptyToPoint_mem_qCofibrations : qCofibrations idLevels emptyToPoint := by
  intro A B p hp
  obtain ⟨hs, hw⟩ := hp
  refine ⟨fun {t b} _ => ?_⟩
  obtain ⟨a, ha⟩ := surjective_of_acyclic p (hw ()) (hs ()) (b.hom ())
  exact ⟨⟨{ l := TopCat.ofHom ⟨fun _ => a, continuous_const⟩
            fac_left := by ext x; exact Empty.elim x
            fac_right := by ext u; exact ha }⟩⟩

/-- `∅ → ∗` is not a level acyclic q-cofibration (it is a q-cofibration and level fibration but
no level equivalence). Catches acyclicity read as ⸢level fibration⸣.
Catalogue: ht-def-cofibration-model-category-2. -/
theorem emptyToPoint_not_levelAcyclicQCofibrations :
    ¬ levelAcyclicQCofibrations idLevels emptyToPoint := fun h =>
  not_weakHomotopyEquivalences_emptyToPoint (((inf_iff _ _ _).1 h).1 ())

/-- Degenerate case: for `d ∈ skD`, `F_d(∂𝔻⁰ → 𝔻⁰) ∈ FI`, and `∂𝔻⁰` is empty (the cell
`F_d(∅ → ∗)`). Catches `FI` built on `I` starting at `n = 1` (the `n = 0` cell dropped).
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingQCofibrations_zero {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) (skD : Set D) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d)
    {d : D} (hd : d ∈ skD) :
    generatingQCofibrations ev skD F adj ((F d).map (TopCat.diskBoundaryInclusion.{u} 0)) ∧
      IsEmpty (TopCat.diskBoundary.{u} 0) :=
  ⟨⟨d, hd, ⟨⟨0⟩⟩⟩, ⟨fun ⟨x, hx⟩ => by simp [Subsingleton.elim x 0] at hx⟩⟩

/-- Every map in `J` (`TopCat.diskCylinderInclusions`) has a retraction (the projection
`𝔻ⁿ × I → 𝔻ⁿ`). Catches `J` replaced by the boundary inclusions (`∅ → ∗` has no retraction).
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem diskCylinderInclusions_retraction {A B : TopCat.{u}} (j : A ⟶ B)
    (hj : TopCat.diskCylinderInclusions j) : ∃ r : B ⟶ A, j ≫ r = 𝟙 A := by
  obtain ⟨n⟩ := hj
  exact ⟨TopCat.ofHom ContinuousMap.fst, by ext; rfl⟩

/-- Every map in `FJ` has a retraction (free functors preserve them). Catches `FJ` built on
`I` instead of `J`.
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingAcyclicQCofibrations_retraction {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) (skD : Set D) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d)
    {X Y : E} (f : X ⟶ Y) (hf : generatingAcyclicQCofibrations ev skD F adj f) :
    ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨d, -, ⟨hj⟩⟩ := hf
  obtain ⟨r, hr⟩ := diskCylinderInclusions_retraction _ hj
  exact ⟨(F d).map r, by rw [← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id]⟩

/-- `F_d(∂𝔻ⁿ → 𝔻ⁿ) ∈ FI` for `d ∈ skD`. Catches `FI` built on `J`, or on the wrong free functor.
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingQCofibrations_mem {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) (skD : Set D) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d)
    {d : D} (hd : d ∈ skD) (n : ℕ) :
    generatingQCofibrations ev skD F adj ((F d).map (TopCat.diskBoundaryInclusion n)) :=
  ⟨d, hd, ⟨⟨n⟩⟩⟩

/-- `F_d(i₀) ∈ FJ` for `d ∈ skD`, `i₀` the inclusion at `0`. Catches `J` at the other end `1`,
or `FJ` built on `I`.
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingAcyclicQCofibrations_mem {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) (skD : Set D) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d)
    {d : D} (hd : d ∈ skD) (n : ℕ) :
    generatingAcyclicQCofibrations ev skD F adj ((F d).map (TopCat.diskCylinderInclusion n)) :=
  ⟨d, hd, ⟨⟨n⟩⟩⟩

/-- Degenerate case: with `skD = ∅`, `FI` is empty. Catches `skD` ignored (all of `D` used).
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingQCofibrations_empty {E : Type u₁} [Category.{v₁} E] {D : Type w}
    (ev : D → E ⥤ TopCat.{u}) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d) :
    generatingQCofibrations ev ∅ F adj = ⊥ := by
  ext X Y f
  exact ⟨fun ⟨_, h, _⟩ => (Set.notMem_empty _ h).elim, fun h => h.elim⟩

variable {D : Type u₁} [Category.{u} D] [HasZeroMorphisms D]
  [∀ a b : D, TopologicalSpace (a ⟶ b)]

/-- The homotopy cofiber is formed objectwise: at each object it is the pushout of the component
of `f` and the cone inclusion of the value of `X`, so a map out of it is a map out of `Y d`
together with a based null homotopy of its restriction along `f d`. -/
theorem homotopyCofiber_isPushout_app {X Y : DSpace D} (f : X ⟶ Y) (d : D) :
    ∃ (inl : Y.obj.obj d ⟶ (homotopyCofiber f).obj.obj d)
      (inr : PointedTopCat.cone.obj (X.obj.obj d) ⟶ (homotopyCofiber f).obj.obj d),
      IsPushout (f.hom.app d) (PointedTopCat.coneInclusion.app (X.obj.obj d)) inl inr := by
  let g := X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion
  have h : IsPushout (f.hom.app d) (g.app d) ((pushout.inl f.hom g).app d)
      ((pushout.inr f.hom g).app d) :=
    (IsPushout.of_hasPushout f.hom g).map ((evaluation D PointedTopCat.{u}).obj d)
  have hg : g.app d = PointedTopCat.coneInclusion.app (X.obj.obj d) := by simp [g]
  exact ⟨_, _, hg ▸ h⟩

/-- In `Cf`, the image of every point of `Y` hit by `f` is joined to the basepoint by a path
(through the cone on `X`). Catches a pushout along a map other than the cone inclusion.
Catalogue: ht-def-homotopy-cofiber. -/
theorem homotopyCofiber_joined {X Y : DSpace D} (f : X ⟶ Y) (d : D)
    (x : (X.obj.obj d).right) :
    Joined (((pushout.inl f.hom (X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj
      PointedTopCat.coneInclusion)).app d).right.hom ((f.hom.app d).right.hom x))
      ((homotopyCofiber f).obj.obj d).pt := by
  set g := X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion
  have hc : ((pushout.inl f.hom g).app d).right.hom ((f.hom.app d).right.hom x) =
      ((pushout.inr f.hom g).app d).right.hom (conePoint (X.obj.obj d) x 0) :=
    congrArg (fun φ : X.obj ⟶ pushout f.hom g => (φ.app d).right.hom x) pushout.condition
  have hb : ((pushout.inr f.hom g).app d).right.hom (PointedTopCat.cone.obj (X.obj.obj d)).pt =
      ((homotopyCofiber f).obj.obj d).pt :=
    ConcreteCategory.congr_hom (Under.w ((pushout.inr f.hom g).app d)) PUnit.unit
  rw [hc, ← hb]
  exact ⟨Path.map
    { toFun := conePoint (X.obj.obj d) x
      continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (conePoint_eq_pt (X.obj.obj d) x 0).2 }
    ((pushout.inr f.hom g).app d).right.hom.continuous⟩

/-- The homotopy cofiber of the identity is not a point where `X` is not: it contains the cone,
unlike the strict cofiber `X/X = ∗`. Catches `Cf` computed as the strict cofiber `Y/f(X)`.
Catalogue: ht-def-homotopy-cofiber. -/
theorem homotopyCofiber_id_nontrivial (X : DSpace D) (d : D) (x : (X.obj.obj d).right)
    (hx : x ≠ (X.obj.obj d).pt) :
    ∃ a b : ((homotopyCofiber (𝟙 X)).obj.obj d).right, a ≠ b := by
  set g := X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion
  have : IsIso ((Under.forget _).map ((pushout.inr (𝟙 X.obj) g).app d)) := inferInstance
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((Under.forget _).map ((pushout.inr (𝟙 X.obj) g).app d))).1
  exact ⟨_, _, fun h => hx (coneInclusion_injective _ (hinj (a₁ := conePoint (X.obj.obj d) x 0)
    (a₂ := conePoint (X.obj.obj d) (X.obj.obj d).pt 0) h))⟩

/-- In the homotopy cofiber of an identity, the image of a point at the end `0` is the base point
only for the base point. -/
theorem homotopyCofiber_id_pt_iff (X : DSpace D) (d : D) (x : (X.obj.obj d).right) :
    ((pushout.inl (𝟙 X.obj) (X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj
        PointedTopCat.coneInclusion)).app d).right.hom x = ((homotopyCofiber (𝟙 X)).obj.obj d).pt ↔
      x = (X.obj.obj d).pt := by
  set g := X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion
  have : IsIso ((Under.forget _).map ((pushout.inr (𝟙 X.obj) g).app d)) := inferInstance
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((Under.forget _).map ((pushout.inr (𝟙 X.obj) g).app d))).1
  have hb : ((pushout.inl (𝟙 X.obj) g).app d).right.hom (X.obj.obj d).pt =
      ((homotopyCofiber (𝟙 X)).obj.obj d).pt :=
    ConcreteCategory.congr_hom (Under.w ((pushout.inl (𝟙 X.obj) g).app d)) PUnit.unit
  have hc : ∀ z, ((pushout.inl (𝟙 X.obj) g).app d).right.hom z =
      ((pushout.inr (𝟙 X.obj) g).app d).right.hom (conePoint (X.obj.obj d) z 0) := fun z =>
    congrArg (fun φ : X.obj ⟶ pushout (𝟙 X.obj) g => (φ.app d).right.hom z) pushout.condition
  refine ⟨fun h => ?_, fun h => h ▸ hb⟩
  rw [← hb, hc, hc] at h
  exact coneInclusion_injective _ (hinj h)

/-- Up to height `s / 2` the cone follows the homotopy `H`, above it the cone is rescaled. -/
noncomputable def coneFollow {X Z : PointedTopCat.{u}} (h : PointedTopCat.cone.obj X ⟶ Z)
    (H : C(X.right × I, Z.right)) (p : (X.right × I) × I) : Z.right :=
  if 2 * (p.1.2 : ℝ) ≤ p.2 then
    H (p.1.1, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) - 2 * p.1.2))
  else h.right.hom (conePoint X p.1.1
    (Set.projIcc 0 1 zero_le_one ((2 * (p.1.2 : ℝ) - p.2) / (2 - p.2))))

/-- The homotopy extension over the reduced cone, with its value on every point. -/
theorem coneInclusion_extend_formula {X Z : PointedTopCat.{u}}
    (h : PointedTopCat.cone.obj X ⟶ Z) (H : C(X.right × I, Z.right))
    (hpt : ∀ s, H (X.pt, s) = Z.pt) (h0 : ∀ x, H (x, 0) = h.right.hom (conePoint X x 0)) :
    ∃ K : C((PointedTopCat.cone.obj X).right × I, Z.right),
      (∀ s, K ((PointedTopCat.cone.obj X).pt, s) = Z.pt) ∧ (∀ q, K (q, 0) = h.right.hom q) ∧
        (∀ x s, K (conePoint X x 0, s) = H (x, s)) ∧
          ∀ x t s, K (conePoint X x t, s) = coneFollow h H ((x, t), s) := by
  have hh : h.right.hom (PointedTopCat.cone.obj X).pt = Z.pt :=
    ConcreteCategory.congr_hom (Under.w h) PUnit.unit
  have hb : ∀ x t, (x = X.pt ∨ t = 1) → h.right.hom (conePoint X x t) = Z.pt := fun x t e =>
    (congrArg h.right.hom (Quot.sound ⟨e, .inr rfl⟩)).trans hh
  let k : C((X.right × I) × I, Z.right) :=
    ⟨coneFollow h H, by
      refine continuous_if_le (by fun_prop) (by fun_prop) (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (h.right.hom.continuous.comp (continuous_quot_mk.comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_projIcc.comp
            (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)))))) fun p hp => ?_
      · linarith [p.2.2.2]
      · simp only [hp, sub_self, zero_div, Set.projIcc_left]
        exact h0 _⟩
  let k' : C(X.right × I, C(I, Z.right)) := k.curry
  have hk : ∀ p : X.right × I, (p.1 = X.pt ∨ p.2 = 1) → ∀ s, k' p s = Z.pt := by
    rintro ⟨x, t⟩ e s
    show (if _ then _ else _) = Z.pt
    split_ifs with hle
    · rcases e with rfl | rfl
      · exact hpt _
      · exact absurd hle (by have := s.2.2; simp; linarith)
    · refine hb _ _ (e.imp id ?_)
      rintro rfl
      have : (2 : ℝ) - s ≠ 0 := by have := s.2.2; linarith
      simp [div_self this]
  let K₀ : C((PointedTopCat.cone.obj X).right, C(I, Z.right)) :=
    ⟨Quot.lift k' fun p q r => ContinuousMap.ext fun s =>
      (hk p r.1 s).trans (hk q r.2 s).symm, continuous_quot_lift _ k'.continuous⟩
  refine ⟨K₀.uncurry, fun s => hk (X.pt, 1) (.inl rfl) s, fun q => ?_, fun x s => ?_,
    fun _ _ _ => rfl⟩
  · induction q using Quot.ind with | mk p => ?_
    obtain ⟨x, t⟩ := p
    show (if _ then _ else _) = h.right.hom (conePoint X x t)
    split_ifs with hle
    · obtain rfl : t = 0 := Subtype.ext
        (le_antisymm (show (t : ℝ) ≤ 0 by simp at hle; linarith) t.2.1)
      simpa using h0 x
    · simp [mul_div_cancel_left₀]
  · show (if _ then _ else _) = H (x, s)
    rw [if_pos (by simpa using s.2.1)]
    simp

/-- The inclusion of the end `0` in the reduced cone is an h-cofibration: a based homotopy of
its restriction extends over the cone, by pushing the cone up along the homotopy. -/
theorem coneInclusion_extend {X Z : PointedTopCat.{u}} (h : PointedTopCat.cone.obj X ⟶ Z)
    (H : C(X.right × I, Z.right)) (hpt : ∀ s, H (X.pt, s) = Z.pt)
    (h0 : ∀ x, H (x, 0) = h.right.hom (conePoint X x 0)) :
    ∃ K : C((PointedTopCat.cone.obj X).right × I, Z.right),
      (∀ s, K ((PointedTopCat.cone.obj X).pt, s) = Z.pt) ∧ (∀ q, K (q, 0) = h.right.hom q) ∧
        ∀ x s, K (conePoint X x 0, s) = H (x, s) := by
  obtain ⟨K, hb, h1, h2, -⟩ := coneInclusion_extend_formula h H hpt h0
  exact ⟨K, hb, h1, h2⟩

/-- The cone inclusion `X → CX` of a `D`-space is an h-cofibration of `D`-spaces: a homotopy of
the restriction of a map out of `CX`, natural in the object of `D`, extends to a homotopy of the
map that is again natural. -/
theorem coneInclusion_extend_natural (X : DSpace D) {Z : D ⥤ PointedTopCat.{u}}
    (h : X.obj ⋙ PointedTopCat.cone ⟶ Z)
    (H : ∀ d, C((X.obj.obj d).right × I, (Z.obj d).right))
    (hnat : ∀ {d e : D} (φ : d ⟶ e) x s,
      (Z.map φ).right.hom (H d (x, s)) = H e ((X.obj.map φ).right.hom x, s))
    (hpt : ∀ d s, H d ((X.obj.obj d).pt, s) = (Z.obj d).pt)
    (h0 : ∀ d x, H d (x, 0) = (h.app d).right.hom (conePoint (X.obj.obj d) x 0)) :
    ∃ K : ∀ d, C((PointedTopCat.cone.obj (X.obj.obj d)).right × I, (Z.obj d).right),
      (∀ d s, K d ((PointedTopCat.cone.obj (X.obj.obj d)).pt, s) = (Z.obj d).pt) ∧
      (∀ d q, K d (q, 0) = (h.app d).right.hom q) ∧
      (∀ d x s, K d (conePoint (X.obj.obj d) x 0, s) = H d (x, s)) ∧
      ∀ {d e : D} (φ : d ⟶ e) q s, (Z.map φ).right.hom (K d (q, s)) =
        K e ((PointedTopCat.cone.map (X.obj.map φ)).right.hom q, s) := by
  choose K hb h1 h2 hK using fun d => coneInclusion_extend_formula (h.app d) (H d) (hpt d) (h0 d)
  refine ⟨K, hb, h1, h2, fun {d e} φ q s => ?_⟩
  induction q using Quot.ind with | mk p => ?_
  obtain ⟨x, t⟩ := p
  have hh : ∀ q, (Z.map φ).right.hom ((h.app d).right.hom q) =
      (h.app e).right.hom ((PointedTopCat.cone.map (X.obj.map φ)).right.hom q) := fun q =>
    (congrArg (fun k : PointedTopCat.cone.obj (X.obj.obj d) ⟶ Z.obj e => k.right.hom q)
      (h.naturality φ)).symm
  refine (congrArg (Z.map φ).right.hom (hK d x t s)).trans (Eq.trans ?_ (hK e _ t s).symm)
  simp only [coneFollow]
  split_ifs
  · exact hnat φ _ _
  · exact hh _

/-- The inclusion `Y → Cf` is an h-cofibration, as a pushout of the cone inclusion: a based
homotopy given on `Y` extends over `Cf`. Catches a cofiber formed along a leg which is not an
h-cofibration, as in the strict cofiber. -/
theorem homotopyCofiber_extend {X Y : DSpace D} (f : X ⟶ Y) (d : D) :
    ∃ i : Y.obj.obj d ⟶ (homotopyCofiber f).obj.obj d, ∀ (Z : PointedTopCat.{u})
      (h : (homotopyCofiber f).obj.obj d ⟶ Z) (H : C((Y.obj.obj d).right × I, Z.right)),
      (∀ s, H ((Y.obj.obj d).pt, s) = Z.pt) → (∀ y, H (y, 0) = h.right.hom (i.right.hom y)) →
      ∃ K : C(((homotopyCofiber f).obj.obj d).right × I, Z.right),
        (∀ s, K (((homotopyCofiber f).obj.obj d).pt, s) = Z.pt) ∧
          (∀ q, K (q, 0) = h.right.hom q) ∧ ∀ y s, K (i.right.hom y, s) = H (y, s) := by
  obtain ⟨inl, inr, hp⟩ := homotopyCofiber_isPushout_app f d
  refine ⟨inl, fun Z h H hpt h0 => ?_⟩
  have hw (x : (X.obj.obj d).right) :
      inl.right.hom ((f.hom.app d).right.hom x) = inr.right.hom (conePoint _ x 0) :=
    congrArg (fun φ : X.obj.obj d ⟶ _ => φ.right.hom x) hp.w
  have hf : (f.hom.app d).right.hom (X.obj.obj d).pt = (Y.obj.obj d).pt :=
    ConcreteCategory.congr_hom (Under.w (f.hom.app d)) PUnit.unit
  obtain ⟨K, hKpt, hK0, hKi⟩ := coneInclusion_extend (inr ≫ h)
    (H.comp ⟨fun p => ((f.hom.app d).right.hom p.1, p.2), by fun_prop⟩)
    (fun s => by simp [hf, hpt]) fun x => (h0 _).trans (congrArg h.right.hom (hw x))
  -- based homotopies into `Z` are based maps into the path space of `Z`
  let P : PointedTopCat.{u} := PointedTopCat.of C(I, Z.right) (ContinuousMap.const I Z.pt)
  let a : Y.obj.obj d ⟶ P := Under.homMk (TopCat.ofHom H.curry)
    (by ext ⟨⟩; exact ContinuousMap.ext hpt)
  let b : PointedTopCat.cone.obj (X.obj.obj d) ⟶ P := Under.homMk (TopCat.ofHom K.curry)
    (by ext ⟨⟩; exact ContinuousMap.ext hKpt)
  let m := hp.desc a b (by ext x; exact ContinuousMap.ext fun s => (hKi x s).symm)
  let e : P ⟶ Z := Under.homMk (TopCat.ofHom ⟨fun γ => γ 0, continuous_eval_const 0⟩)
    (by ext ⟨⟩; rfl)
  refine ⟨(show C(_, C(I, Z.right)) from m.right.hom).uncurry, fun s => ?_, fun q => ?_,
    fun y s => ?_⟩
  · exact congrArg (fun γ : C(I, Z.right) => γ s)
      (ConcreteCategory.congr_hom (Under.w m) PUnit.unit)
  · have : m ≫ e = h := hp.hom_ext (by rw [hp.inl_desc_assoc]; ext y; exact h0 y)
      (by rw [hp.inr_desc_assoc]; ext q; exact hK0 q)
    exact congrArg (fun φ : _ ⟶ Z => φ.right.hom q) this
  · exact congrArg (fun φ : Y.obj.obj d ⟶ P => (show C(I, Z.right) from φ.right.hom y) s)
      (hp.inl_desc a b _)

/-- The cone is reduced: where `X d` is a point, the homotopy cofiber is `Y d`. -/
theorem homotopyCofiber_iso_of_subsingleton {X Y : DSpace D} (f : X ⟶ Y) (d : D)
    [Subsingleton (X.obj.obj d).right] :
    Nonempty (Y.obj.obj d ≅ (homotopyCofiber f).obj.obj d) := by
  set g := X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion
  have hpt : ∀ q : (PointedTopCat.cone.obj (X.obj.obj d)).right,
      q = (PointedTopCat.cone.obj (X.obj.obj d)).pt := fun q => by
    induction q using Quot.ind with | mk p => ?_
    exact Quot.sound ⟨.inl (Subsingleton.elim _ _), .inr rfl⟩
  have hi : IsIso (g.app d) := ⟨⟨Under.homMk (TopCat.ofHom
      (ContinuousMap.const _ (X.obj.obj d).pt)) (by ext ⟨⟩; rfl),
    by ext x; exact Subsingleton.elim (α := (X.obj.obj d).right) _ _,
    by ext q; exact (hpt _).trans (hpt q).symm⟩⟩
  have hp : IsPushout (f.hom.app d) (g.app d) ((pushout.inl f.hom g).app d)
      ((pushout.inr f.hom g).app d) :=
    (IsPushout.of_hasPushout f.hom g).map ((evaluation D PointedTopCat.{u}).obj d)
  exact ⟨@asIso _ _ _ _ ((pushout.inl f.hom g).app d) hp.isIso_inl_of_isIso⟩

/-- The homotopy cofiber of an identity map is the cone. -/
theorem homotopyCofiber_id_iso_cone (X : DSpace D) (d : D) :
    Nonempty (PointedTopCat.cone.obj (X.obj.obj d) ≅ (homotopyCofiber (𝟙 X)).obj.obj d) :=
  ⟨(asIso (pushout.inr (𝟙 X.obj) (X.obj.rightUnitor.inv ≫
    Functor.whiskerLeft X.obj PointedTopCat.coneInclusion))).app d⟩

/-- Where `Y d` is a point, the homotopy cofiber is the reduced suspension of `X d`. -/
theorem homotopyCofiber_iso_suspension {X Y : DSpace D} (f : X ⟶ Y) (d : D)
    [Subsingleton (Y.obj.obj d).right] :
    Nonempty ((homotopyCofiber f).obj.obj d ≅
      PointedTopCat.suspension.obj (X.obj.obj d)) := by
  set g := X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion
  let R := PointedTopCat.suspension.obj (X.obj.obj d)
  have hR : ∀ p : (X.obj.obj d).right × I, PointedTopCat.SuspensionCollapsed (X.obj.obj d).pt p →
      (Quot.mk _ p : R.right) = R.pt := fun p hp => Quot.sound ⟨hp, .inl rfl⟩
  let a : Y.obj.obj d ⟶ R := Under.homMk (TopCat.ofHom (ContinuousMap.const _ R.pt))
    (by ext ⟨⟩; rfl)
  let b : PointedTopCat.cone.obj (X.obj.obj d) ⟶ R := Under.homMk (TopCat.ofHom
    ⟨Quot.lift (fun p => (Quot.mk _ p : R.right))
        fun p q h => (hR p (h.1.imp id .inr)).trans (hR q (h.2.imp id .inr)).symm,
      continuous_quot_lift _ continuous_quot_mk⟩)
    (by ext ⟨⟩; exact hR _ (.inl rfl))
  have hp : IsPushout (f.hom.app d) (g.app d) ((pushout.inl f.hom g).app d)
      ((pushout.inr f.hom g).app d) :=
    (IsPushout.of_hasPushout f.hom g).map ((evaluation D PointedTopCat.{u}).obj d)
  have hw : f.hom.app d ≫ a = g.app d ≫ b := by
    ext x
    exact (hR (x, 0) (.inr (.inl rfl))).symm
  let inr := ((pushout.inr f.hom g).app d).right.hom
  have hb : inr (PointedTopCat.cone.obj (X.obj.obj d)).pt = ((pushout f.hom g).obj d).pt :=
    ConcreteCategory.congr_hom (Under.w ((pushout.inr f.hom g).app d)) PUnit.unit
  have hc : ∀ p : (X.obj.obj d).right × I, PointedTopCat.SuspensionCollapsed (X.obj.obj d).pt p →
      inr (Quot.mk _ p) = ((pushout f.hom g).obj d).pt := by
    rintro ⟨x, t⟩ (rfl | rfl | rfl)
    · exact (congrArg inr (Quot.sound ⟨.inl rfl, .inr rfl⟩)).trans hb
    · refine (congrArg (fun k => k.right.hom x) hp.w).symm.trans ?_
      exact (congrArg ((pushout.inl f.hom g).app d).right.hom
        (Subsingleton.elim (α := (Y.obj.obj d).right) _ _)).trans
          (ConcreteCategory.congr_hom (Under.w ((pushout.inl f.hom g).app d)) PUnit.unit)
    · exact (congrArg inr (Quot.sound ⟨.inr rfl, .inr rfl⟩)).trans hb
  let j : R ⟶ (pushout f.hom g).obj d := Under.homMk (TopCat.ofHom
    ⟨Quot.lift (fun p => inr (Quot.mk _ p)) fun p q h => (hc p h.1).trans (hc q h.2).symm,
      continuous_quot_lift _ (inr.continuous.comp continuous_quot_mk)⟩)
    (by ext ⟨⟩; exact hc _ (.inl rfl))
  refine ⟨(⟨hp.desc a b hw, j, hp.hom_ext ?_ ?_, ?_⟩ : (pushout f.hom g).obj d ≅ R)⟩
  · rw [hp.inl_desc_assoc, Category.comp_id]
    ext y
    exact ((congrArg ((pushout.inl f.hom g).app d).right.hom
      (Subsingleton.elim (α := (Y.obj.obj d).right) y _)).trans
        (ConcreteCategory.congr_hom (Under.w ((pushout.inl f.hom g).app d)) PUnit.unit)).trans
          (ConcreteCategory.congr_hom (Under.w j) PUnit.unit).symm |>.symm
  · rw [hp.inr_desc_assoc, Category.comp_id]
    ext q
    induction q using Quot.ind
    rfl
  · ext r
    induction r using Quot.ind with | mk p => ?_
    exact congrArg (fun k => k.right.hom (Quot.mk _ p)) (hp.inr_desc a b hw)

end HomotopicalAlgebra.DiagramSpace

namespace PointedCGWHTop

open HomotopicalAlgebra TopCat.modelCategoryQuillen

variable {X Y : WalkingSpan ⥤ PointedCGWHTop.{u, w}} (f : X ⟶ Y)

/-- A map of spans is a weak equivalence iff `fᵢ`, `fⱼ`, `fₖ` are. Catches a class testing only
the apex or only the legs.
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
theorem spanWeakEquivalences_iff : spanWeakEquivalences f ↔
    weakEquivalences _ (f.app WalkingSpan.zero) ∧ weakEquivalences _ (f.app WalkingSpan.left) ∧
      weakEquivalences _ (f.app WalkingSpan.right) := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h₀, h₁, h₂⟩ j => ?_⟩
  rcases j with _ | ⟨_ | _⟩
  exacts [h₀, h₁, h₂]

/-- A map of spans is a fibration iff `fᵢ`, `fⱼ`, `fₖ` are. Catches a class testing only the
apex or using weak equivalences.
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
theorem spanFibrations_iff : spanFibrations f ↔
    fibrations _ (f.app WalkingSpan.zero) ∧ fibrations _ (f.app WalkingSpan.left) ∧
      fibrations _ (f.app WalkingSpan.right) := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h₀, h₁, h₂⟩ j => ?_⟩
  rcases j with _ | ⟨_ | _⟩
  exacts [h₀, h₁, h₂]

/-- A cofibration of spans lifts against every levelwise acyclic fibration of spans. Catches
levelwise (injective-type) cofibrations and lifting on the wrong side.
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
theorem spanCofibrations_hasLiftingProperty (hf : spanCofibrations f)
    {A B : WalkingSpan ⥤ PointedCGWHTop.{u, w}} (g : A ⟶ B) (hg₁ : spanFibrations g)
    (hg₂ : spanWeakEquivalences g) : HasLiftingProperty f g :=
  hf g ((inf_iff _ _ _).2 ⟨hg₁, hg₂⟩)

/-- Degenerate case: every isomorphism of spans is a span cofibration. Catches a cofibration class
not closed under isomorphisms (for instance one demanding a non-invertible latching condition).
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
theorem spanCofibrations_of_isIso [IsIso f] : spanCofibrations f := by
  delta spanCofibrations
  exact fun _ _ _ _ => inferInstance

/-- The span `T ← A → T` with apex `A` and a terminal object `T` at both legs. -/
abbrev apexSpan {C : Type*} [Category C] {T : C} (hT : IsTerminal T) (A : C) :
    WalkingSpan ⥤ C :=
  span (hT.from A) (hT.from A)

/-- The map of spans `apexSpan A ⟶ apexSpan B` given by `p` at the apex and `𝟙 T` at the legs. -/
def apexSpanMap {C : Type*} [Category C] {T : C} (hT : IsTerminal T) {A B : C} (p : A ⟶ B) :
    apexSpan hT A ⟶ apexSpan hT B where
  app
    | none => p
    | some .left => 𝟙 T
    | some .right => 𝟙 T
  naturality := by rintro (_ | _ | _) (_ | _ | _) g <;> cases g <;> simp

/-- The map `X ⟶ apexSpan A` given by a map `u : X(i) ⟶ A` out of the apex. -/
def toApexSpan {C : Type*} [Category C] {T : C} (hT : IsTerminal T) {A : C}
    (X : WalkingSpan ⥤ C) (u : X.obj WalkingSpan.zero ⟶ A) : X ⟶ apexSpan hT A where
  app
    | none => u
    | some .left => hT.from (X.obj WalkingSpan.left)
    | some .right => hT.from (X.obj WalkingSpan.right)
  naturality := by rintro (_ | _ | _) (_ | _ | _) g <;> cases g <;> simp

/-- The apex component of a projective cofibration of spans lifts against every acyclic
fibration `p : A ⟶ B`, when some terminal `T` has `𝟙 T` an acyclic fibration: lift against
`apexSpanMap p`, levelwise `p`, `𝟙 T`, `𝟙 T`. -/
theorem app_zero_llp {C : Type*} [Category C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations C] {T : C} (hT : IsTerminal T) (hTf : fibrations C (𝟙 T))
    (hTw : weakEquivalences C (𝟙 T)) {X Y : WalkingSpan ⥤ C} (f : X ⟶ Y)
    (hf : levelProjectiveCofibrations (fun j : WalkingSpan => (evaluation WalkingSpan C).obj j) f) :
    (fibrations C ⊓ weakEquivalences C).llp (f.app WalkingSpan.zero) := by
  intro A B p hp
  obtain ⟨hpf, hpw⟩ := (inf_iff _ _ _).1 hp
  have hR : (HomotopicalAlgebra.levelFibrations
      (fun j : WalkingSpan => (evaluation WalkingSpan C).obj j) ⊓
      levelWeakEquivalences (fun j : WalkingSpan => (evaluation WalkingSpan C).obj j))
      (apexSpanMap hT p) := by
    refine (inf_iff _ _ _).2 ⟨?_, ?_⟩ <;> rintro (_ | _ | _)
    exacts [hpf, hTf, hTf, hpw, hTw, hTw]
  have := hf _ hR
  refine ⟨fun {u v} sq => ?_⟩
  have sq' : CommSq (toApexSpan hT X u) f (apexSpanMap hT p) (toApexSpan hT Y v) := ⟨by
    ext (_ | _ | _)
    · exact sq.w
    all_goals exact hT.hom_ext _ _⟩
  exact ⟨⟨{ l := sq'.lift.app WalkingSpan.zero
            fac_left :=
              (NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app sq'.fac_left _)
            fac_right :=
              (NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app sq'.fac_right _) }⟩⟩

/-- The one-point space is terminal in `T`. -/
noncomputable def isTerminalOnePoint : IsTerminal
    (⟨CompactlyGenerated.of.{u} PUnit.{w + 1}, by constructor; intros; exact isClosed_discrete _⟩ :
      CGWHTop.{u, w}) :=
  IsTerminal.isTerminalOfObj (ObjectProperty.ι _ ⋙ CompactlyGenerated.compactlyGeneratedToTop) _
    TopCat.isTerminalPUnit

/-- The basepoint `∗` of `T*` (the one-point space based at its point). -/
abbrev terminalPoint : PointedCGWHTop.{u, w} := Under.mk (𝟙 _)

/-- The basepoint `∗` is terminal in `T*`. -/
noncomputable def isTerminalPoint : IsTerminal terminalPoint.{u, w} :=
  IsTerminal.ofUniqueHom
    (fun _ => Under.homMk (isTerminalOnePoint.from _) (isTerminalOnePoint.hom_ext _ _))
    fun _ _ => Under.UnderMorphism.ext (isTerminalOnePoint.hom_ext _ _)

/-- `𝟙 ∗` is a fibration of `T*`. -/
theorem fibrations_id_terminalPoint : fibrations PointedCGWHTop.{u, w} (𝟙 terminalPoint) := by
  unfold fibrations
  delta TopCat.modelCategoryQuillen.instFibrationsT
  dsimp only [TopCat.quillenFibrationsOf]
  rw [MorphismProperty.inverseImage_iff, CategoryTheory.Functor.map_id]
  exact MorphismProperty.id_mem _ _

/-- `𝟙 ∗` is a weak equivalence of `T*`. -/
theorem weakEquivalences_id_terminalPoint :
    weakEquivalences PointedCGWHTop.{u, w} (𝟙 terminalPoint) := by
  unfold weakEquivalences
  delta TopCat.modelCategoryQuillen.instWeakEquivalencesT
  dsimp only [TopCat.quillenWeakEquivalencesOf]
  rw [MorphismProperty.inverseImage_iff, CategoryTheory.Functor.map_id]
  unfold DeltaGenerated.weakHomotopyEquivalences
  refine ⟨?_, fun n x => ?_⟩
  · convert Function.bijective_id using 1
    funext q
    induction q using ZerothHomotopy.rec
    rfl
  · constructor
    · intro a b h
      exact Quotient.inductionOn₂' a b (fun a b h => h) h
    · intro b
      exact Quotient.inductionOn' b fun b => ⟨Quotient.mk'' b, rfl⟩

/-- The apex component `fᵢ` of a span cofibration is a cofibration of `T*` (lifting through
`ev_i ⊣ (B ↦ ∗ ← B → ∗)`). Catches levelwise cofibrations of the legs only and lifting against
level fibrations or level weak equivalences alone.
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
theorem spanCofibrations_app_zero (hf : spanCofibrations f) :
    cofibrations PointedCGWHTop.{u, w} (f.app WalkingSpan.zero) :=
  app_zero_llp isTerminalPoint fibrations_id_terminalPoint weakEquivalences_id_terminalPoint f hf

end PointedCGWHTop

namespace HomotopicalAlgebra.DiagramSpace

/-- `ℕ`-graded spaces with the evaluations as levels. -/
abbrev gradedLevels : ℕ → (ℕ → TopCat.{0}) ⥤ TopCat.{0} := fun n => Pi.eval _ n

/-- The graded space `∗` at level `0`, `∅` elsewhere. -/
def pointAtZero : ℕ → TopCat.{0}
  | 0 => TopCat.of Unit
  | _ + 1 => TopCat.of Empty

/-- The graded map `∅ → pointAtZero`: `∅ → ∗` at level `0`, the identity of `∅` elsewhere. -/
def emptyToPointAtZero : ((fun _ => TopCat.of Empty : ℕ → TopCat.{0}) ⟶ pointAtZero) := fun
  | 0 => emptyToPoint
  | _ + 1 => 𝟙 _

/-- `emptyToPointAtZero` is a positive level equivalence, not a level equivalence. Catches
level `0` tested in the positive class.
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
theorem positiveLevelEquivalences_not_levelEquivalences :
    positiveLevelEquivalences gradedLevels emptyToPointAtZero ∧
      ¬ levelEquivalences gradedLevels emptyToPointAtZero := by
  refine ⟨?_, fun h => not_weakHomotopyEquivalences_emptyToPoint (h 0)⟩
  rintro ⟨_ | k, hn⟩
  · exact absurd hn (lt_irrefl 0)
  · exact weakHomotopyEquivalences_id _

/-- `emptyToPointAtZero` is not a positive q-cofibration (a positive level
acyclic fibration with no section; as `∗ → S`). Catches positive q-cofibrations lifting against all
level acyclic fibrations. Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
theorem not_positiveQCofibrations_emptyToPointAtZero :
    ¬ positiveQCofibrations gradedLevels emptyToPointAtZero := by
  intro h
  have hf : levelAcyclicFibrations (fun n : {n : ℕ // 0 < n} => gradedLevels n)
      emptyToPointAtZero := by
    refine (inf_iff _ _ _).2 ⟨?_, ?_⟩ <;> rintro ⟨_ | k, hn⟩
    · exact absurd hn (lt_irrefl 0)
    · exact weakHomotopyEquivalences_id _
    · exact absurd hn (lt_irrefl 0)
    · exact isSerreFibration_id _
  rw [positiveQCofibrations, qCofibrations_eq_llp_levelAcyclicFibrations] at h
  have := h _ hf
  let sq : CommSq (𝟙 _) emptyToPointAtZero emptyToPointAtZero (𝟙 _) := ⟨by simp⟩
  exact Empty.elim ((sq.lift 0).hom ())

/-- `emptyToPointAtZero` is a q-cofibration for all levels (contrast with the positive case).
Catches q-cofibrations defined by lifting against level fibrations only.
Catalogue: ht-def-cofibration-model-category-2. -/
theorem emptyToPointAtZero_mem_qCofibrations : qCofibrations gradedLevels emptyToPointAtZero := by
  intro A B p hp
  obtain ⟨hs, hw⟩ := hp
  refine ⟨fun {t b} _ => ?_⟩
  obtain ⟨a, ha⟩ := surjective_of_acyclic (p 0) (hw 0) (hs 0) ((b 0).hom ())
  let l : pointAtZero ⟶ A := fun
    | 0 => TopCat.ofHom ⟨fun _ => a, continuous_const⟩
    | k + 1 => TopCat.ofHom (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ :
        C(Empty, A (k + 1)))
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · funext n
    ext x
    exact Empty.elim x
  · funext n
    ext x
    rcases n with _ | k
    · exact ha
    · exact Empty.elim x

/-- The graded space `I` at level `0`, `∅` elsewhere. -/
def intervalAtZero : ℕ → TopCat.{0}
  | 0 => TopCat.of I
  | _ + 1 => TopCat.of Empty

/-- The graded map `∗ → I` at level `0`, the identity of `∅` elsewhere. -/
def pointToIntervalAtZero : pointAtZero ⟶ intervalAtZero := fun
  | 0 => pointToInterval
  | _ + 1 => 𝟙 _

/-- `pointToIntervalAtZero` is a positive level fibration, not a level fibration. Catches level `0`
tested in the positive fibrations. Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
theorem positiveLevelFibrations_not_levelFibrations :
    positiveLevelFibrations gradedLevels pointToIntervalAtZero ∧
      ¬ levelFibrations gradedLevels pointToIntervalAtZero := by
  refine ⟨?_, fun h => not_levelFibrations_pointToInterval fun _ => h 0⟩
  rintro ⟨_ | k, hn⟩
  · exact absurd hn (lt_irrefl 0)
  · exact isSerreFibration_id _

/-- Positive level fibrations ignore level `0`: maps agreeing at levels `n > 0` are both or
neither positive level fibrations. Catches level `0` tested.
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
theorem positiveLevelFibrations_congr {E : Type u₁} [Category.{v₁} E] (ev : ℕ → E ⥤ TopCat.{u})
    {X Y : E} (f g : X ⟶ Y) (h : ∀ n, 0 < n → (ev n).map f = (ev n).map g) :
    positiveLevelFibrations ev f ↔ positiveLevelFibrations ev g := by
  refine ⟨fun hf n => ?_, fun hg n => ?_⟩
  · have h1 : TopCat.IsSerreFibration ((ev n).map f) := hf n
    rw [h n n.2] at h1
    exact h1
  · have h1 : TopCat.IsSerreFibration ((ev n).map g) := hg n
    rw [← h n n.2] at h1
    exact h1

/-- If the free functors `F n`, `n > 0`, are a point at level `0` (as `F_n A` for `D`-spectra),
every map of `F⁺I` is an isomorphism at level `0`. Catches `F⁺I` keeping `n = 0`.
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
theorem positiveGeneratingQCofibrations_isIso_zero {E : Type u₁} [Category.{v₁} E]
    (ev : ℕ → E ⥤ TopCat.{u}) (F : ℕ → TopCat.{u} ⥤ E) (adj : ∀ n, F n ⊣ ev n)
    (hF : ∀ n, 0 < n → ∀ A, IsTerminal ((ev 0).obj ((F n).obj A))) {X Y : E} (f : X ⟶ Y)
    (hf : positiveGeneratingQCofibrations ev F adj f) : IsIso ((ev 0).map f) := by
  obtain ⟨n, hn, ⟨_⟩⟩ := hf
  exact isIso_of_isTerminal (hF n hn _) (hF n hn _) _

/-- Likewise every map of `F⁺J` is an isomorphism at level `0`. Catches `F⁺J` keeping `n = 0`.
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
theorem positiveGeneratingAcyclicQCofibrations_isIso_zero {E : Type u₁} [Category.{v₁} E]
    (ev : ℕ → E ⥤ TopCat.{u}) (F : ℕ → TopCat.{u} ⥤ E) (adj : ∀ n, F n ⊣ ev n)
    (hF : ∀ n, 0 < n → ∀ A, IsTerminal ((ev 0).obj ((F n).obj A))) {X Y : E} (f : X ⟶ Y)
    (hf : positiveGeneratingAcyclicQCofibrations ev F adj f) : IsIso ((ev 0).map f) := by
  obtain ⟨n, hn, ⟨_⟩⟩ := hf
  exact isIso_of_isTerminal (hF n hn _) (hF n hn _) _

end HomotopicalAlgebra.DiagramSpace

namespace MatrixGroupSpectrum

open HomotopicalAlgebra

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- `K⁺ ⊆ K`: the positive generating acyclic q-cofibrations are among MMSS's `K`. Catches `kₙ □ j`
(`J` for `I`) and `F⁺J` built on the wrong set.
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
theorem positiveStableGenerating_le (T : SpaceTensor.{u} G)
    (P : ∀ n, FreeOnSphere.{u} G (n + 1) 1) (Q : ∀ n, FreeOnSphere.{u} G n 0)
    (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (adj : ∀ n, F n ⊣ spaceEval n) :
    positiveStableGeneratingAcyclicQCofibrations T P Q F adj ≤
      stableGeneratingAcyclicQCofibrations T P Q F adj TopCat.diskBoundaryInclusions
        TopCat.diskCylinderInclusions := by
  intro X Y f hf
  rcases (sup_iff _ _ _).1 hf with ⟨n, -, hJ⟩ | ⟨n, -, hK⟩
  · exact (sup_iff _ _ _).2 (.inl ⟨n, Set.mem_univ _, hJ⟩)
  · exact (sup_iff _ _ _).2 (.inr ⟨n, hK⟩)

/-- `K⁺` depends only on `P n`, `Q n`, `F n`, `adj n` for `n > 0`: choices agreeing at every
`n > 0` give the same set. Catches `K⁺` keeping `k₀ □ i` (or `F₀ j`).
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
theorem positiveStableGenerating_congr (T : SpaceTensor.{u} G)
    (P P' : ∀ n, FreeOnSphere.{u} G (n + 1) 1) (Q Q' : ∀ n, FreeOnSphere.{u} G n 0)
    (F F' : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (adj : ∀ n, F n ⊣ spaceEval n)
    (adj' : ∀ n, F' n ⊣ spaceEval n) (hP : ∀ n, 0 < n → P n = P' n)
    (hQ : ∀ n, 0 < n → Q n = Q' n) (hF : ∀ n, 0 < n →
      (⟨F n, adj n⟩ : Σ L : TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G, L ⊣ spaceEval n) =
        ⟨F' n, adj' n⟩) :
    positiveStableGeneratingAcyclicQCofibrations T P Q F adj =
      positiveStableGeneratingAcyclicQCofibrations T P' Q' F' adj' := by
  have key : ∀ {P₁ P₂ : ∀ n, FreeOnSphere.{u} G (n + 1) 1} {Q₁ Q₂ : ∀ n, FreeOnSphere.{u} G n 0}
      {F₁ F₂ : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G} {a₁ : ∀ n, F₁ n ⊣ spaceEval n}
      {a₂ : ∀ n, F₂ n ⊣ spaceEval n}, (∀ n, 0 < n → P₁ n = P₂ n) → (∀ n, 0 < n → Q₁ n = Q₂ n) →
      (∀ n, 0 < n → (⟨F₁ n, a₁ n⟩ : Σ L : TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G,
        L ⊣ spaceEval n) = ⟨F₂ n, a₂ n⟩) →
      positiveStableGeneratingAcyclicQCofibrations T P₁ Q₁ F₁ a₁ ≤
        positiveStableGeneratingAcyclicQCofibrations T P₂ Q₂ F₂ a₂ := by
    intro P₁ P₂ Q₁ Q₂ F₁ F₂ a₁ a₂ hP hQ hF X Y f hf
    rcases (sup_iff _ _ _).1 hf with ⟨n, hn, hJ⟩ | ⟨n, hn, hK⟩
    · rw [show F₁ n = F₂ n from congrArg Sigma.fst (hF n hn)] at hJ
      exact (sup_iff _ _ _).2 (.inl ⟨n, hn, hJ⟩)
    · refine (sup_iff _ _ _).2 (.inr ⟨n, hn, ?_⟩)
      rw [← hP n hn, ← hQ n hn]
      exact hK
  exact le_antisymm (key hP hQ hF)
    (key (fun n hn => (hP n hn).symm) (fun n hn => (hQ n hn).symm) fun n hn => (hF n hn).symm)

end MatrixGroupSpectrum

namespace HomotopicalAlgebra.DiagramSpace

/-- `FI` for one level (`ev = F = 𝟭`) contains `i₀ : ∂𝔻⁰ → 𝔻⁰ = ∅ → ∗`. Catches `FI` built on `I`
from `n = 1` (every source then nonempty) and `FI` built on `J` (sources `𝔻ⁿ`).
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingQCofibrations_id_diskBoundaryInclusion_zero :
    generatingQCofibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) Set.univ
      (fun _ => 𝟭 TopCat.{0}) (fun _ => Adjunction.id)
      ((𝟭 TopCat.{0}).map (TopCat.diskBoundaryInclusion.{0} 0)) :=
  ⟨PUnit.unit, Set.mem_univ _, ⟨⟨0⟩⟩⟩

/-- `FJ` for one level contains `j₀ : 𝔻⁰ → 𝔻⁰ × I`, `x ↦ (x, 0)`. Catches `J` at the other end
`x ↦ (x, 1)`. Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingAcyclicQCofibrations_id_diskCylinderInclusion_zero :
    generatingAcyclicQCofibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) Set.univ
      (fun _ => 𝟭 TopCat.{0}) (fun _ => Adjunction.id)
      ((𝟭 TopCat.{0}).map (TopCat.diskCylinderInclusion.{0} 0)) :=
  ⟨PUnit.unit, Set.mem_univ _, ⟨⟨0⟩⟩⟩

/-- Every map of `FJ` for one level has a retraction. Catches `FJ` built on `I` (`∅ → ∗` has
none). Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
theorem generatingAcyclicQCofibrations_id_retraction :
    ∀ {X Y : TopCat.{0}} (f : X ⟶ Y), generatingAcyclicQCofibrations
      (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) Set.univ (fun _ => 𝟭 TopCat.{0})
      (fun _ => Adjunction.id) f → ∃ r : Y ⟶ X, f ≫ r = 𝟙 X :=
  fun f hf => generatingAcyclicQCofibrations_retraction _ _ _ _ f hf

/-- Degenerate case: with no levels (`D = ∅`) the identity of `∗` is a level equivalence.
Catches `∃ d` for `∀ d`.
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem levelEquivalences_pempty_id :
    levelEquivalences (fun d : PEmpty.{1} => (PEmpty.elim d : TopCat.{0} ⥤ TopCat.{0}))
      (𝟙 (TopCat.of PUnit.{1})) := by
  intro d
  exact d.elim

/-- `∅ → ∗` is a level fibration for one level. Catches level fibrations read as weak
equivalences (`∅ → ∗` is none).
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem levelFibrations_emptyToUnit :
    levelFibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0})
      (TopCat.ofHom (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ : C(Empty, Unit))) :=
  fun _ => isSerreFibration_emptyToPoint

/-- For a single level given by the identity functor of `TopCat`, the q-cofibrations are exactly
the maps with the left lifting property against the level acyclic fibrations. This catches a
definition of level acyclic fibrations without the level equivalence condition (`∅ → ∗` does not
lift against itself).
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
theorem qCofibrations_id_eq_llp :
    qCofibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) =
      (levelAcyclicFibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0})).llp :=
  qCofibrations_eq_llp_levelAcyclicFibrations _

/-- On the chain `0 ≤ 1 ≤ 2` with level `x ↦ {∗ | 2 ≤ x}` (`∅, ∅, ∗`), the map `0 ⟶ 2` is a
q-cofibration: an acyclic `p : a ⟶ b` under `2 ≤ b` has `2 ≤ a`. Catches the right lifting
property for the left one (`0 ⟶ 2` does not lift on the right of `0 ⟶ 1`).
Catalogue: ht-def-cofibration-model-category-2. -/
theorem qCofibrations_fin_three :
    qCofibrations (fun _ : PUnit.{1} =>
      ({ obj := fun x => TopCat.of {_u : Unit // 2 ≤ x}
         map := fun f => TopCat.ofHom ⟨fun p => ⟨p.1, p.2.trans (leOfHom f)⟩,
           continuous_subtype_val.subtype_mk _⟩ } : Fin 3 ⥤ TopCat.{0}))
      (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
  intro A B p hp
  obtain ⟨-, hw⟩ := hp
  refine ⟨fun {t b} _ => ?_⟩
  have hw0 : TopCat.weakHomotopyEquivalences _ := hw ()
  obtain ⟨a, -⟩ := hw0.1.2 (ZerothHomotopy.mk (⟨(), leOfHom b⟩ : {_u : Unit // 2 ≤ B}))
  obtain ⟨x, -⟩ := ZerothHomotopy.mk_surjective a
  exact ⟨⟨{ l := homOfLE x.2
            fac_left := Subsingleton.elim _ _
            fac_right := Subsingleton.elim _ _ }⟩⟩

/-- `∅ → ∗` is not a level acyclic q-cofibration for one level. Catches acyclicity read as
⸢level fibration⸣ (`∅ → ∗` is a q-cofibration and a Serre fibration).
Catalogue: ht-def-cofibration-model-category-2. -/
theorem not_levelAcyclicQCofibrations_emptyToUnit :
    ¬ levelAcyclicQCofibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0})
      (TopCat.ofHom (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ : C(Empty, Unit))) :=
  emptyToPoint_not_levelAcyclicQCofibrations

/-- With levels `ev 0 = 𝟭` and `ev n = ∗` for `n > 0`, `∅ → ∗` is a positive level equivalence
and `∗ → I` a positive level fibration. Catches level `0` tested in either positive class.
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
theorem positiveLevel_emptyToUnit_pointToInterval :
    positiveLevelEquivalences (fun n : ℕ => if n = 0 then 𝟭 TopCat.{0} else
        (Functor.const TopCat.{0}).obj (TopCat.of Unit))
      (TopCat.ofHom (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ : C(Empty, Unit))) ∧
    positiveLevelFibrations (fun n : ℕ => if n = 0 then 𝟭 TopCat.{0} else
        (Functor.const TopCat.{0}).obj (TopCat.of Unit))
      (TopCat.ofHom (ContinuousMap.const Unit (0 : I)) : TopCat.of Unit ⟶ TopCat.of I) := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩ <;> obtain _ | k := n
  · exact absurd hn (lt_irrefl 0)
  · exact weakHomotopyEquivalences_id _
  · exact absurd hn (lt_irrefl 0)
  · exact isSerreFibration_id _

/-- With levels `ev 0 = 𝟭` and `ev n = ∗` for `n > 0`, `∅ → ∗` is not a positive q-cofibration
(it is a positive level acyclic fibration with no section). Catches positive q-cofibrations
lifting against all level acyclic fibrations.
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
theorem not_positiveQCofibrations_emptyToUnit :
    ¬ positiveQCofibrations (fun n : ℕ => if n = 0 then 𝟭 TopCat.{0} else
        (Functor.const TopCat.{0}).obj (TopCat.of Unit))
      (TopCat.ofHom
        (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ : C(Empty, Unit))) := by
  intro h
  rw [positiveQCofibrations, qCofibrations_eq_llp_levelAcyclicFibrations] at h
  have hfib : positiveLevelFibrations (fun n : ℕ => if n = 0 then 𝟭 TopCat.{0} else
      (Functor.const TopCat.{0}).obj (TopCat.of Unit))
      (TopCat.ofHom
        (⟨fun x => Empty.elim x, continuous_of_discreteTopology⟩ : C(Empty, Unit))) := by
    rintro ⟨_ | k, hn⟩
    · exact absurd hn (lt_irrefl 0)
    · exact isSerreFibration_id _
  have := h _ ((inf_iff _ _ _).2 ⟨positiveLevel_emptyToUnit_pointToInterval.1, hfib⟩)
  let sq : CommSq (𝟙 (TopCat.of Empty)) (TopCat.ofHom (⟨fun x => Empty.elim x,
    continuous_of_discreteTopology⟩ : C(Empty, Unit))) (TopCat.ofHom (⟨fun x => Empty.elim x,
    continuous_of_discreteTopology⟩ : C(Empty, Unit))) (𝟙 _) := ⟨by simp⟩
  exact Empty.elim (sq.lift.hom ())

/-- For `D`-spaces `Discrete ℕ ⥤ TopCat` with free functors `evaluationLeftAdjoint`, every map of
`F⁺I` has an empty source at level `0` (`Fₙ A` is empty at `0` for `n > 0`). Catches `F⁺I` keeping
`n = 0` (`F₀(∂𝔻¹ → 𝔻¹)` has source `∂𝔻¹ ≠ ∅` at `0`).
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
theorem positiveGeneratingQCofibrations_discrete_isEmpty_zero :
    ∀ {X Y : Discrete ℕ ⥤ TopCat.{0}} (f : X ⟶ Y), positiveGeneratingQCofibrations
      (fun n => (evaluation (Discrete ℕ) TopCat.{0}).obj ⟨n⟩)
      (fun n => evaluationLeftAdjoint TopCat.{0} (⟨n⟩ : Discrete ℕ))
      (fun n => evaluationAdjunctionRight TopCat.{0} (⟨n⟩ : Discrete ℕ)) f →
      IsEmpty (X.obj ⟨0⟩) := by
  intro X Y f hf
  obtain ⟨n, hn, h⟩ := hf
  cases h with
  | @map A B g hg =>
    refine ⟨fun z => ?_⟩
    obtain ⟨i, -⟩ := (TopCat.sigmaIsoSigma.{0, 0}
      (fun _ : (⟨n⟩ : Discrete ℕ) ⟶ ⟨0⟩ => A)).hom.hom z
    have h0 : n = 0 := Discrete.eq_of_hom i
    subst h0
    exact absurd hn (lt_irrefl 0)

/-- Likewise every map of `F⁺J` has an empty source at level `0`. Catches `F⁺J` keeping `n = 0`
(`F₀ j₀` has source `𝔻⁰ ≠ ∅` at `0`).
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
theorem positiveGeneratingAcyclicQCofibrations_discrete_isEmpty_zero :
    ∀ {X Y : Discrete ℕ ⥤ TopCat.{0}} (f : X ⟶ Y), positiveGeneratingAcyclicQCofibrations
      (fun n => (evaluation (Discrete ℕ) TopCat.{0}).obj ⟨n⟩)
      (fun n => evaluationLeftAdjoint TopCat.{0} (⟨n⟩ : Discrete ℕ))
      (fun n => evaluationAdjunctionRight TopCat.{0} (⟨n⟩ : Discrete ℕ)) f →
      IsEmpty (X.obj ⟨0⟩) := by
  intro X Y f hf
  obtain ⟨n, hn, h⟩ := hf
  cases h with
  | @map A B g hg =>
    refine ⟨fun z => ?_⟩
    obtain ⟨i, -⟩ := (TopCat.sigmaIsoSigma.{0, 0}
      (fun _ : (⟨n⟩ : Discrete ℕ) ⟶ ⟨0⟩ => A)).hom.hom z
    have h0 : n = 0 := Discrete.eq_of_hom i
    subst h0
    exact absurd hn (lt_irrefl 0)

end HomotopicalAlgebra.DiagramSpace

namespace HomotopicalAlgebra.DiagramSpace

/-- Based sets with a compatible group structure form a discrete example: over the category of
abelian groups, with discrete sets of homomorphisms, the underlying set based at `0` is a
`D`-space. -/
theorem exists_dSpace_addCommGrp :
    letI : ∀ a b : AddCommGrpCat.{0}, TopologicalSpace (a ⟶ b) := fun _ _ => ⊥
    ∃ (X : DSpace AddCommGrpCat.{0}) (d : AddCommGrpCat.{0}) (x : (X.obj.obj d).right),
      DiscreteTopology (X.obj.obj d).right ∧ x ≠ (X.obj.obj d).pt := by
  obtain ⟨-, Y, d, y, -, -, -, hd, hy⟩ := exists_dSpace_point_discrete
  exact ⟨Y, d, y, hd, hy⟩

/-- Over abelian groups the homotopy cofiber of the identity of such a `D`-space has two distinct
points that a path joins: the cone is there, although the values of the `D`-space are discrete.
Catches a cofiber that is a point, or that leaves out the cone.
Catalogue: ht-def-homotopy-cofiber. -/
theorem exists_homotopyCofiber_id_joined :
    letI : ∀ a b : AddCommGrpCat.{0}, TopologicalSpace (a ⟶ b) := fun _ _ => ⊥
    ∃ (X : DSpace AddCommGrpCat.{0}) (d : AddCommGrpCat.{0}),
      (∀ a b : (X.obj.obj d).right, Joined a b → a = b) ∧
        ∃ a b : ((homotopyCofiber (𝟙 X)).obj.obj d).right, a ≠ b ∧ Joined a b := by
  let : ∀ a b : AddCommGrpCat.{0}, TopologicalSpace (a ⟶ b) := fun _ _ => ⊥
  obtain ⟨X, d, x, hd, hx⟩ := exists_dSpace_addCommGrp
  refine ⟨X, d, fun a b h => h.elim fun γ => ?_, _, _, fun h => hx ?_,
    homotopyCofiber_joined (𝟙 X) d x⟩
  · have := hd
    exact (γ.source.symm.trans (PreconnectedSpace.constant inferInstance γ.continuous)).trans
      γ.target
  · have key := homotopyCofiber_id_pt_iff X d x
    exact key.1 h

end HomotopicalAlgebra.DiagramSpace
