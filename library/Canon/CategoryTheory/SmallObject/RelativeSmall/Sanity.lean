import Canon.CategoryTheory.SmallObject.RelativeSmall
import Canon.CategoryTheory.SmallObject.Basic

namespace CategoryTheory

open Limits Opposite MorphismProperty

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {C : Type u} [Category.{v} C]

/-- Relative to the class of all maps, `κ`-smallness relative to `W` is the absolute
`κ`-smallness `IsCardinalSmall` of `Canon.CategoryTheory.SmallObject.Basic`.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.isCardinalSmallRelativeTo_top_iff (X : C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    (⊤ : MorphismProperty C).IsCardinalSmallRelativeTo X κ ↔ IsCardinalSmall X κ := by
  constructor
  · intro h μ _ hμ F _
    exact h μ hμ F fun _ _ g ↦ top_apply (F.map g)
  · intro h μ _ hμ F _ _
    exact h μ hμ F

/-- Relative to the isomorphisms every object is `κ`-small: a sequence of isomorphisms has its
initial term as colimit, and `Hom(X, -)` preserves that colimit.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.isCardinalSmallRelativeTo_isomorphisms (X : C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : (isomorphisms C).IsCardinalSmallRelativeTo X κ := by
  intro μ _ _ F _ hF
  have : ∀ (i j : μ.ord.ToType) (g : i ⟶ j), IsIso (F.map g) := fun _ _ g ↦ hF g
  have : ∀ (i j : μ.ord.ToType) (g : i ⟶ j),
      IsIso ((F ⋙ coyoneda.obj (Opposite.op X)).map g) :=
    fun _ _ g ↦ inferInstanceAs (IsIso ((coyoneda.obj (Opposite.op X)).map (F.map g)))
  have : Nonempty μ.ord.ToType :=
    Ordinal.nonempty_toType_iff.2 (Fact.out : μ.IsRegular).ord_pos.ne'
  let : OrderBot μ.ord.ToType := WellFoundedLT.toOrderBot μ.ord.ToType
  refine preservesColimit_of_preserves_colimit_cocone (colimitOfDiagramInitial isInitialBot F)
    (IsColimit.ofIsoColimit
      (colimitOfDiagramInitial isInitialBot (F ⋙ coyoneda.obj (Opposite.op X)))
      (Cocone.ext (Iso.refl _) fun j ↦ ?_))
  simp [Functor.map_inv]

/-- `κ`-smallness relative to `W` is antitone in `W`: fewer sequences are tested.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.IsCardinalSmallRelativeTo.of_le {W W' : MorphismProperty C} {X : C}
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (h : W'.IsCardinalSmallRelativeTo X κ)
    (hW : W ≤ W') : W.IsCardinalSmallRelativeTo X κ :=
  fun μ _ hμ F _ hF ↦ h μ hμ F fun _ _ g ↦ hW _ (hF g)

/-- An object that is `κ`-small relative to `W` for one regular cardinal `κ` is small
relative to `W`.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.IsCardinalSmallRelativeTo.isSmallRelativeTo {W : MorphismProperty C}
    {X : C} {κ : Cardinal.{w}} [Fact κ.IsRegular] (h : W.IsCardinalSmallRelativeTo X κ) :
    IsSmallRelativeTo.{w} W X :=
  ⟨κ, inferInstance, h⟩

/-- Relative to the isomorphisms every object is small (already `ℵ₀`-small).
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.isSmallRelativeTo_isomorphisms (X : C) :
    IsSmallRelativeTo.{w} (isomorphisms C) X :=
  (isCardinalSmallRelativeTo_isomorphisms X Cardinal.aleph0.{w}).isSmallRelativeTo

/-- An example away from the isomorphisms: in `Type w` the one-point type is `ℵ₀`-small
relative to the class of all maps, since `Hom(PUnit, -)` is isomorphic to the identity functor.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.isCardinalSmallRelativeTo_top_punit :
    (⊤ : MorphismProperty (Type w)).IsCardinalSmallRelativeTo PUnit.{w + 1}
      Cardinal.aleph0.{w} := by
  intro μ _ _ F _ _
  exact preservesColimit_of_natIso F Coyoneda.punitIso.symm

/-- A non-example: in `Type w` the natural numbers are not `ℵ₀`-small relative to the class
of all maps. The `ω`-chain of initial segments `{k | k < n}` has colimit `ℕ`, and the identity
of `ℕ` factors through no stage.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.not_isCardinalSmallRelativeTo_top_uliftNat :
    ¬ (⊤ : MorphismProperty (Type w)).IsCardinalSmallRelativeTo (ULift.{w} ℕ)
      Cardinal.aleph0.{w} := by
  intro h
  have hty : Ordinal.lift.{0}
      (@Ordinal.type (Cardinal.aleph0.{w}.ord.ToType) (· < ·) inferInstance) =
      Ordinal.lift.{w} (@Ordinal.type ℕ (· < ·) inferInstance) := by
    rw [Ordinal.type_toType, Cardinal.ord_aleph0, Ordinal.type_nat_lt, Ordinal.lift_omega0,
      Ordinal.lift_omega0]
  let e : Cardinal.aleph0.{w}.ord.ToType ≃o ℕ :=
    OrderIso.ofRelIsoLT (Ordinal.lift_type_eq.1 hty).some
  let G : ℕ ⥤ Type w :=
    { obj n := ULift.{w} {k : ℕ // k < n}
      map {m n} f := TypeCat.ofHom fun x ↦
        ⟨⟨x.down.1, lt_of_lt_of_le x.down.2 (leOfHom f)⟩⟩ }
  let F := e.equivalence.functor ⋙ G
  have hF := h Cardinal.aleph0 le_rfl F fun _ _ _ ↦ trivial
  let c : Cocone F :=
    { pt := ULift.{w} ℕ
      ι := { app j := TypeCat.ofHom fun x ↦ ⟨x.down.1⟩ } }
  let φ : ULift.{w} ℕ ⟶ colimit F := TypeCat.ofHom fun k ↦
    colimit.ι F (e.symm (k.down + 1)) ⟨⟨k.down, by simp⟩⟩
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (Opposite.op (ULift.{w} ℕ))) (colimit.isColimit F)) φ
  let g' : ULift.{w} ℕ ⟶ F.obj j := g
  have hg' : g' ≫ colimit.ι F j = φ := hg
  have key := congrArg
    (fun (ψ : ULift.{w} ℕ ⟶ colimit F) ↦ ((ψ ≫ colimit.desc F c) ⟨e j⟩).down) hg'
  have hlt : (g' ⟨e j⟩).down.1 < e j := (g' ⟨e j⟩).down.2
  have h1 : ((g' ≫ colimit.ι F j) ≫ colimit.desc F c) ⟨e j⟩ = ⟨(g' ⟨e j⟩).down.1⟩ := by
    rw [Category.assoc, colimit.ι_desc]
    rfl
  have h2 : (φ ≫ colimit.desc F c) ⟨e j⟩ = ⟨e j⟩ := by
    simp [φ, c]
  simp only [h1, h2] at key
  omega

/-- A non-example on the least element of the index: `⊥` is not
a limit element, so a test sequence may start at any object. In `Type w` let `W` be the class of
the maps with nonempty source. The natural numbers are not `ℵ₀`-small relative to `W`: the
`ω`-chain of the segments `{k | k ≤ n}` has all its maps in `W`, starts at a one-point type, has
colimit `ℕ`, and the identity of `ℕ` factors through no stage. No sequence with maps in `W`
starts at the empty type, the initial object of `Type w`: if `F(⊥)` had to be initial (`0` counted
as a limit ordinal), no sequence would be tested and every object would be small relative to `W`.
See more: Schwede, Symmetric spectra, Appendix A, §1.1, unnumbered (Transfinite composition;
Relatively small objects), p. 416.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.not_isCardinalSmallRelativeTo_nonemptySource_uliftNat :
    ¬ MorphismProperty.IsCardinalSmallRelativeTo
      (fun (A B : Type w) (_ : A ⟶ B) ↦ Nonempty A) (ULift.{w} ℕ) Cardinal.aleph0.{w} := by
  intro h
  have hty : Ordinal.lift.{0}
      (@Ordinal.type (Cardinal.aleph0.{w}.ord.ToType) (· < ·) inferInstance) =
      Ordinal.lift.{w} (@Ordinal.type ℕ (· < ·) inferInstance) := by
    rw [Ordinal.type_toType, Cardinal.ord_aleph0, Ordinal.type_nat_lt, Ordinal.lift_omega0,
      Ordinal.lift_omega0]
  let e : Cardinal.aleph0.{w}.ord.ToType ≃o ℕ :=
    OrderIso.ofRelIsoLT (Ordinal.lift_type_eq.1 hty).some
  let G : ℕ ⥤ Type w :=
    { obj n := ULift.{w} {k : ℕ // k ≤ n}
      map {m n} f := TypeCat.ofHom fun x ↦
        ⟨⟨x.down.1, le_trans x.down.2 (leOfHom f)⟩⟩ }
  let F := e.equivalence.functor ⋙ G
  have hF := h Cardinal.aleph0 le_rfl F fun i _ _ ↦
    show Nonempty (ULift.{w} {k : ℕ // k ≤ e i}) from ⟨⟨⟨0, Nat.zero_le _⟩⟩⟩
  let c : Cocone F :=
    { pt := ULift.{w} ℕ
      ι := { app j := TypeCat.ofHom fun x ↦ ⟨x.down.1⟩ } }
  let φ : ULift.{w} ℕ ⟶ colimit F := TypeCat.ofHom fun k ↦
    colimit.ι F (e.symm k.down) ⟨⟨k.down, by simp⟩⟩
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (Opposite.op (ULift.{w} ℕ))) (colimit.isColimit F)) φ
  let g' : ULift.{w} ℕ ⟶ F.obj j := g
  have hg' : g' ≫ colimit.ι F j = φ := hg
  have key := congrArg
    (fun (ψ : ULift.{w} ℕ ⟶ colimit F) ↦ ((ψ ≫ colimit.desc F c) ⟨e j + 1⟩).down) hg'
  have hle : (g' ⟨e j + 1⟩).down.1 ≤ e j := (g' ⟨e j + 1⟩).down.2
  have h1 : ((g' ≫ colimit.ι F j) ≫ colimit.desc F c) ⟨e j + 1⟩ =
      ⟨(g' ⟨e j + 1⟩).down.1⟩ := by
    rw [Category.assoc, colimit.ι_desc]
    rfl
  have h2 : (φ ≫ colimit.desc F c) ⟨e j + 1⟩ = ⟨e j + 1⟩ := by
    simp [φ, c]
  simp only [h1, h2] at key
  omega

/-- A row where the continuity of the sequences is used, away from the isomorphisms and from
the class of all maps. In the poset of ordinals let `W` hold the identities and the maps whose
target is a successor ordinal. A continuous `μ`-sequence in `W`, `μ ≥ ℵ₁` regular, is eventually
constant: otherwise its values at the first limit of an `ω`-chain of jumps would be a limit
ordinal reached by a map of `W`. So `ω₁` is `ℵ₁`-small relative to `W`. Without continuity
the sequence `α ↦ α + 1` on `ω₁` has colimit `ω₁` and no stage receives a map from `ω₁`.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.isCardinalSmallRelativeTo_succTarget_ord_aleph_one :
    (letI : Fact (Cardinal.aleph.{w} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
    MorphismProperty.IsCardinalSmallRelativeTo
      (fun (a b : Ordinal.{w}) (_ : a ⟶ b) ↦ a = b ∨ ¬ Order.IsSuccPrelimit b)
      (Cardinal.aleph.{w} 1).ord (Cardinal.aleph.{w} 1)) := by
  intro μ hμf hκμ F _ hF
  have hμ : μ.IsRegular := hμf.out
  have hmono : ∀ {i j : μ.ord.ToType}, i ≤ j → F.obj i ≤ F.obj j :=
    fun h ↦ leOfHom (F.map (homOfLE h))
  have hev : ∃ i₀ : μ.ord.ToType, ∀ j, i₀ ≤ j → F.obj j = F.obj i₀ := by
    by_contra! hne
    have hnext : ∀ i, ∃ j, i < j ∧ F.obj i < F.obj j := by
      intro i
      obtain ⟨j, hij, hne'⟩ := hne i
      exact ⟨j, lt_of_le_of_ne hij (by rintro rfl; exact hne' rfl),
        lt_of_le_of_ne (hmono hij) (Ne.symm hne')⟩
    choose nx hnx1 hnx2 using hnext
    have : Nonempty μ.ord.ToType := Ordinal.nonempty_toType_iff.2 hμ.ord_pos.ne'
    let s : ℕ → μ.ord.ToType := fun n ↦ nx^[n] (Classical.arbitrary _)
    have hs : ∀ n, s n < s (n + 1) ∧ F.obj (s n) < F.obj (s (n + 1)) := fun n ↦ by
      simp only [s, Function.iterate_succ_apply']
      exact ⟨hnx1 _, hnx2 _⟩
    let E : Set.Iio μ.ord ≃o μ.ord.ToType := Ordinal.ToType.mk
    have hT : (⨆ n, (E.symm (s n)).1) < μ.ord := by
      refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun n ↦ (E.symm (s n)).2
      rw [Ordinal.lift_uzero, hμ.cof_ord, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact Cardinal.aleph0_lt_aleph_one.trans_le hκμ
    let m : μ.ord.ToType := E ⟨_, hT⟩
    have hlt_m : ∀ a, a < m ↔ ∃ n, a < s n := by
      intro a
      rw [← E.symm.lt_iff_lt, OrderIso.symm_apply_apply, ← Subtype.coe_lt_coe,
        Ordinal.lt_iSup_iff]
      exact exists_congr fun n ↦ by rw [Subtype.coe_lt_coe, E.symm.lt_iff_lt]
    have hsm : ∀ n, s n < m := fun n ↦ (hlt_m _).2 ⟨n + 1, (hs n).1⟩
    have hlim : Order.IsSuccLimit m := by
      refine ⟨fun hmin ↦ (hsm 0).not_ge (hmin (hsm 0).le), fun a hcov ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hlt_m a).1 hcov.lt
      exact hcov.2 hn (hsm n)
    have hc := F.isColimitOfIsWellOrderContinuous m hlim
    have hub : ∀ b : Ordinal.{w}, (∀ i, i < m → F.obj i ≤ b) → F.obj m ≤ b := fun b hb ↦
      leOfHom (hc.desc ⟨b, { app i := homOfLE (hb i.1 i.2) }⟩)
    have hpre : Order.IsSuccPrelimit (F.obj m) := by
      rw [Order.isSuccPrelimit_iff_succ_lt]
      intro c hcm
      have : ∃ n, c < F.obj (s n) := by
        by_contra! h'
        refine (hub c fun i hi ↦ ?_).not_gt hcm
        obtain ⟨n, hn⟩ := (hlt_m i).1 hi
        exact (hmono hn.le).trans (h' n)
      obtain ⟨n, hn⟩ := this
      exact (Order.succ_le_of_lt hn).trans_lt ((hs n).2.trans_le (hmono (hsm (n + 1)).le))
    rcases hF (homOfLE (hsm 0).le) with h | h
    · exact ((hs 0).2.trans_le (hmono (hsm 1).le)).ne h
    · exact h hpre
  obtain ⟨i₀, hi₀⟩ := hev
  let R := (Subtype.mono_coe (· ∈ Set.Ici i₀)).functor ⋙ F
  have : PreservesColimit R (coyoneda.obj (Opposite.op (Cardinal.aleph.{w} 1).ord)) := by
    have : ∀ (a b : Set.Ici i₀) (g : a ⟶ b), IsIso (R.map g) := fun a b g ↦ by
      have hab : R.obj b = R.obj a := (hi₀ b.1 b.2).trans (hi₀ a.1 a.2).symm
      exact ⟨⟨homOfLE hab.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have : ∀ (a b : Set.Ici i₀) (g : a ⟶ b),
        IsIso ((R ⋙ coyoneda.obj (Opposite.op (Cardinal.aleph.{w} 1).ord)).map g) :=
      fun _ _ g ↦ inferInstanceAs
        (IsIso ((coyoneda.obj (Opposite.op (Cardinal.aleph.{w} 1).ord)).map (R.map g)))
    refine preservesColimit_of_preserves_colimit_cocone
      (colimitOfDiagramInitial isInitialBot R)
      (IsColimit.ofIsoColimit (colimitOfDiagramInitial isInitialBot
        (R ⋙ coyoneda.obj (Opposite.op (Cardinal.aleph.{w} 1).ord)))
        (Cocone.ext (Iso.refl _) fun j ↦ ?_))
    simp [Functor.map_inv]
  exact Functor.Final.preservesColimit_of_comp (Subtype.mono_coe (· ∈ Set.Ici i₀)).functor

/-- Smallness without a cardinal, on the same test object: in the poset of
ordinals, `ω₁` is small relative to the class of the identities and the maps whose target is a
successor ordinal. The witness is `ℵ₁`, by
`MorphismProperty.isCardinalSmallRelativeTo_succTarget_ord_aleph_one`.
Catalogue: ht-def-small-object-relative-smallness. -/
theorem MorphismProperty.isSmallRelativeTo_ord_aleph_one :
    MorphismProperty.IsSmallRelativeTo.{w}
      (fun (a b : Ordinal.{w}) (_ : a ⟶ b) ↦ a = b ∨ ¬ Order.IsSuccPrelimit b)
      (Cardinal.aleph.{w} 1).ord :=
  ⟨Cardinal.aleph.{w} 1, ⟨Cardinal.isRegular_aleph_one⟩,
    MorphismProperty.isCardinalSmallRelativeTo_succTarget_ord_aleph_one⟩

end CategoryTheory

namespace CategoryTheory

open Limits Opposite MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Agreement with Mathlib (`Ordinal`).
Two well-ordered types have the same order type in `Ordinal` exactly when they are
order-isomorphic, and every ordinal is the order type of a well-ordered type. The third clause
says how this enters the module: `IsCardinalSmallRelativeTo` indexes its sequences by the one
representative `μ.ord.ToType` of the ordinal `μ.ord`, and the notion does not depend on that
choice. `X` is `κ`-small relative to `W` exactly when, for every regular `μ ≥ κ`, `Hom(X, -)`
preserves the colimit of every continuous sequence with maps in `W` that is indexed by any
well-ordered type of order type `μ.ord`.
See more: Schwede, Symmetric spectra, Appendix A, §1.1, unnumbered (Ordinals and cardinals),
p. 416.
Catalogue: ht-def-ordinal-number. -/
theorem ordinal_agreement :
    (∀ (α β : Type w) [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β],
      @Ordinal.type α (· < ·) inferInstance = @Ordinal.type β (· < ·) inferInstance ↔
        Nonempty (α ≃o β)) ∧
      (∀ γ : Ordinal.{w}, ∃ (α : Type w) (_ : LinearOrder α) (_ : WellFoundedLT α),
        @Ordinal.type α (· < ·) inferInstance = γ) ∧
      ∀ (W : MorphismProperty C) (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular],
        W.IsCardinalSmallRelativeTo X κ ↔
          ∀ (μ : Cardinal.{w}) [Fact μ.IsRegular], κ ≤ μ →
            ∀ (α : Type w) [LinearOrder α] [WellFoundedLT α],
              @Ordinal.type α (· < ·) inferInstance = μ.ord →
                ∀ (F : α ⥤ C) [F.IsWellOrderContinuous],
                  (∀ ⦃i j : α⦄ (g : i ⟶ j), W (F.map g)) →
                    PreservesColimit F (coyoneda.obj (op X)) := by
  refine ⟨fun α β _ _ _ _ ↦ ?_, fun γ ↦ ⟨γ.ToType, inferInstance, inferInstance,
    Ordinal.type_toType γ⟩, ?_⟩
  · exact Ordinal.type_eq.trans
      ⟨fun ⟨e⟩ ↦ ⟨OrderIso.ofRelIsoLT e⟩, fun ⟨e⟩ ↦ ⟨e.toRelIsoLT⟩⟩
  · intro W X κ _
    constructor
    · intro h μ _ hμ α _ _ hα F _ hF
      obtain ⟨r⟩ := Ordinal.type_eq.1 (hα.trans (Ordinal.type_toType μ.ord).symm)
      let e : α ≃o μ.ord.ToType := OrderIso.ofRelIsoLT r
      have := h μ hμ (e.symm.equivalence.functor ⋙ F)
        fun _ _ g ↦ hF (e.symm.equivalence.functor.map g)
      exact Functor.Final.preservesColimit_of_comp e.symm.equivalence.functor
    · intro h μ _ hμ F _ hF
      exact h μ hμ μ.ord.ToType (Ordinal.type_toType μ.ord) F hF

/-- Agreement with Mathlib (`Ordinal.ToType`, with its order instances).
The type `γ.ToType` with Mathlib's order has order type `γ`, it is order-isomorphic to
the set of the ordinals below `γ`, and it is well ordered (every nonempty subset has a least
element). The fourth clause says how this enters the module: the sequences that
`IsCardinalSmallRelativeTo` tests may be indexed by the set `Set.Iio μ.ord` of the ordinals below
`μ.ord` itself (which lives one universe up) in place of `μ.ord.ToType`. `X` is `κ`-small
relative to `W` exactly when, for every regular `μ ≥ κ`, `Hom(X, -)` preserves the colimit of
every continuous functor `Set.Iio μ.ord ⥤ C` with maps in `W`.
See more: Schwede, Symmetric spectra, Appendix A, §1.1, unnumbered (Ordinals and cardinals),
p. 416.
Catalogue: ht-def-ordinal-number. -/
theorem ordinal_toType_agreement (γ : Ordinal.{w}) :
    @Ordinal.type γ.ToType (· < ·) inferInstance = γ ∧
      Nonempty (Set.Iio γ ≃o γ.ToType) ∧
      (∀ s : Set γ.ToType, s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, m ≤ x) ∧
      ∀ (W : MorphismProperty C) (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular],
        W.IsCardinalSmallRelativeTo X κ ↔
          ∀ (μ : Cardinal.{w}) [Fact μ.IsRegular], κ ≤ μ →
            ∀ (F : Set.Iio μ.ord ⥤ C) [F.IsWellOrderContinuous],
              (∀ ⦃i j : Set.Iio μ.ord⦄ (g : i ⟶ j), W (F.map g)) →
                PreservesColimit F (coyoneda.obj (op X)) := by
  refine ⟨Ordinal.type_toType γ, ⟨Ordinal.ToType.mk⟩, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨m, hm, h⟩ := (wellFounded_lt (α := γ.ToType)).has_min s hs
    exact ⟨m, hm, fun x hx ↦ not_lt.1 (h x hx)⟩
  · intro W X κ _
    constructor
    · intro h μ _ hμ F _ hF
      let e : Set.Iio μ.ord ≃o μ.ord.ToType := Ordinal.ToType.mk
      have := h μ hμ (e.symm.equivalence.functor ⋙ F)
        fun _ _ g ↦ hF (e.symm.equivalence.functor.map g)
      exact Functor.Final.preservesColimit_of_comp e.symm.equivalence.functor
    · intro h μ _ hμ F _ hF
      let e : Set.Iio μ.ord ≃o μ.ord.ToType := Ordinal.ToType.mk
      have := h μ hμ (e.equivalence.functor ⋙ F)
        fun _ _ g ↦ hF (e.equivalence.functor.map g)
      exact Functor.Final.preservesColimit_of_comp e.equivalence.functor

/-- Agreement with Mathlib (`Preorder.smallCategory` on `μ.ord.ToType`).
A map `i ⟶ k` of the category `μ.ord.ToType` is the relation `i ≤ k` (`homOfLE`), and this is
how the poset category enters the module. Let `X` be `κ`-small relative to `W`, let `μ ≥ κ` be
regular, `F` a `μ`-sequence with maps in `W` and `c` a colimit cocone of `F`. Then the natural
map from the colimit of the hom-sets `Hom(X, F(i))` to `Hom(X, c.pt)` is a bijection in the
elementary sense. Every map `X ⟶ c.pt` factors through a stage `F(i)`; and two maps
`g : X ⟶ F(i)` and `g' : X ⟶ F(j)` have the same composite to `c.pt` exactly when they agree
after the maps `F(i ≤ k)` and `F(j ≤ k)` to some stage `k` above `i` and `j`. The test object is
an arbitrary sequence in an arbitrary category, whose hom-sets need not be subsingletons.
See more: Schwede, Symmetric spectra, Appendix A, §1.1, unnumbered (Ordinals and cardinals;
Relatively small objects), p. 416.
Catalogue: ht-def-ordinal-number. -/
theorem ordinal_smallCategory_agreement {W : MorphismProperty C} {X : C}
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (h : W.IsCardinalSmallRelativeTo X κ)
    (μ : Cardinal.{w}) [Fact μ.IsRegular] (hμ : κ ≤ μ) (F : μ.ord.ToType ⥤ C)
    [F.IsWellOrderContinuous] (hF : ∀ ⦃i j : μ.ord.ToType⦄ (g : i ⟶ j), W (F.map g))
    {c : Cocone F} (hc : IsColimit c) :
    (∀ f : X ⟶ c.pt, ∃ (i : μ.ord.ToType) (g : X ⟶ F.obj i), g ≫ c.ι.app i = f) ∧
      ∀ (i j : μ.ord.ToType) (g : X ⟶ F.obj i) (g' : X ⟶ F.obj j),
        g ≫ c.ι.app i = g' ≫ c.ι.app j ↔
          ∃ (k : μ.ord.ToType) (hi : i ≤ k) (hj : j ≤ k),
            g ≫ F.map (homOfLE hi) = g' ≫ F.map (homOfLE hj) := by
  have := h μ hμ F hF
  have hc' := isColimitOfPreserves (coyoneda.obj (op X)) hc
  refine ⟨fun f ↦ ?_, fun i j g g' ↦ ?_⟩
  · obtain ⟨i, g, hg⟩ := Types.jointly_surjective_of_isColimit hc' f
    exact ⟨i, g, hg⟩
  · refine (Types.FilteredColimit.isColimit_eq_iff (F ⋙ coyoneda.obj (op X)) hc'
      (xi := g) (xj := g')).trans ⟨?_, ?_⟩
    · rintro ⟨k, a, b, hk⟩
      exact ⟨k, leOfHom a, leOfHom b, hk⟩
    · rintro ⟨k, hi, hj, hk⟩
      exact ⟨k, homOfLE hi, homOfLE hj, hk⟩

/-- Agreement with Mathlib (`CategoryTheory.Functor.IsWellOrderContinuous`).
When the colimits of the restrictions `V|_{<m}` exist, `V` is well-order-continuous exactly
when, at every limit element `m`, the natural map `colim V|_{<m} ⟶ V(m)` is an isomorphism.
The least element is not a limit element, so nothing is asked there. The second clause says how
this enters the module: `IsCardinalSmallRelativeTo` tests exactly the functors
`F : μ.ord.ToType ⥤ C` that satisfy the printed condition, that at every limit element `m` the
cocone `F|_{<m} ⟶ F(m)` is a colimit. `X` is `κ`-small relative to `W` exactly when, for every
regular `μ ≥ κ`, `Hom(X, -)` preserves the colimit of every such functor with maps in `W`.
Regime: the source assumes `C` cocomplete; here only the colimits of the restrictions `V|_{<m}`
are assumed to exist, and in the second clause none.
See more: Schwede, Symmetric spectra, Appendix A, §1.1, unnumbered (Transfinite composition),
p. 416.
Catalogue: ht-def-transfinite-composite. -/
theorem isWellOrderContinuous_iff {J : Type w} [PartialOrder J]
    (V : J ⥤ C) [∀ m : J, HasColimit ((Set.principalSegIio m).monotone.functor ⋙ V)] :
    (V.IsWellOrderContinuous ↔ ∀ m : J, Order.IsSuccLimit m →
      IsIso (colimit.desc ((Set.principalSegIio m).monotone.functor ⋙ V)
        ((Set.principalSegIio m).cocone V))) ∧
      ∀ (W : MorphismProperty C) (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular],
        W.IsCardinalSmallRelativeTo X κ ↔
          ∀ (μ : Cardinal.{w}) [Fact μ.IsRegular], κ ≤ μ → ∀ F : μ.ord.ToType ⥤ C,
            (∀ m : μ.ord.ToType, Order.IsSuccLimit m →
              Nonempty (IsColimit ((Set.principalSegIio m).cocone F))) →
            (∀ ⦃i j : μ.ord.ToType⦄ (g : i ⟶ j), W (F.map g)) →
              PreservesColimit F (coyoneda.obj (op X)) := by
  refine ⟨⟨fun h m hm ↦ ?_, fun h ↦ ⟨fun m hm ↦ ?_⟩⟩, ?_⟩
  · have hiso : IsIso ((colimit.isColimit
        ((Set.principalSegIio m).monotone.functor ⋙ V)).coconePointUniqueUpToIso
          (V.isColimitOfIsWellOrderContinuous m hm)).hom := inferInstance
    exact hiso
  · have : IsIso ((colimit.isColimit ((Set.principalSegIio m).monotone.functor ⋙ V)).desc
        ((Set.principalSegIio m).cocone V)) := h m hm
    exact ⟨IsColimit.ofPointIso (colimit.isColimit _)⟩
  · intro W X κ _
    constructor
    · intro h μ _ hμ F hF' hF
      have : F.IsWellOrderContinuous := ⟨hF'⟩
      exact h μ hμ F hF
    · intro h μ _ hμ F _ hF
      exact h μ hμ F (fun m hm ↦ ⟨F.isColimitOfIsWellOrderContinuous m hm⟩) hF

/-- Agreement with Mathlib (`CategoryTheory.TransfiniteCompositionOfShape`).
In a category with colimits, a map `f` carries the structure of a transfinite composition of
shape `J` exactly when there is a `J`-sequence `V` (a functor continuous at every limit element)
such that `f` is, up to isomorphism of arrows, the map `V(⊥) ⟶ colim V`. The second clause says
how this enters the module: if `Z` is `κ`-small relative to `W`, `μ ≥ κ` is regular and
`f : X ⟶ Y` is presented as a transfinite composition `t` of shape `μ.ord.ToType` all of whose
maps `t.F(i ≤ j)` lie in `W`, then every map `Z ⟶ Y` factors through a stage `t.F(j)` of the
composition.
Regime: the source assumes `C` cocomplete; Mathlib's structure asks only for the one colimit at
hand (it is part of the data), so `HasColimitsOfSize.{w, w} C` is imposed here.
See more: Schwede, Symmetric spectra, Appendix A, §1.1, unnumbered (Transfinite composition;
Relatively small objects), p. 416.
Catalogue: ht-def-transfinite-composite. -/
theorem transfiniteComposite_iff [HasColimitsOfSize.{w, w} C]
    (J : Type w) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] {X Y : C}
    (f : X ⟶ Y) :
    (Nonempty (TransfiniteCompositionOfShape J f) ↔
      ∃ (V : J ⥤ C) (_ : V.IsWellOrderContinuous),
        Nonempty (Arrow.mk f ≅ Arrow.mk (colimit.ι V ⊥))) ∧
      ∀ (W : MorphismProperty C) (Z : C) (κ : Cardinal.{w}) [Fact κ.IsRegular],
        W.IsCardinalSmallRelativeTo Z κ → ∀ (μ : Cardinal.{w}) [Fact μ.IsRegular], κ ≤ μ →
          ∀ [SuccOrder μ.ord.ToType] [OrderBot μ.ord.ToType]
            (t : TransfiniteCompositionOfShape μ.ord.ToType f),
            (∀ ⦃i j : μ.ord.ToType⦄ (g : i ⟶ j), W (t.F.map g)) →
              ∀ φ : Z ⟶ Y, ∃ (j : μ.ord.ToType) (g : Z ⟶ t.F.obj j),
                g ≫ t.incl.app j = φ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h⟩
    refine ⟨h.F, h.isWellOrderContinuous, ⟨Arrow.isoMk h.isoBot.symm
      (h.isColimit.coconePointUniqueUpToIso (colimit.isColimit h.F)) ?_⟩⟩
    have hc := h.isColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit h.F) ⊥
    simp only [Arrow.mk_hom, Iso.symm_hom, ← h.fac, Category.assoc]
    rw [hc]
    rfl
  · rintro ⟨V, hV, ⟨e⟩⟩
    let t : TransfiniteCompositionOfShape J (colimit.ι V ⊥) :=
      { F := V
        isoBot := Iso.refl _
        isWellOrderContinuous := hV
        incl := (colimit.cocone V).ι
        isColimit := colimit.isColimit V
        fac := by simp }
    exact ⟨t.ofArrowIso e.symm⟩
  · intro W Z κ _ h μ _ hμ _ _ t ht φ
    have := h μ hμ t.F ht
    obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (coyoneda.obj (op Z)) t.isColimit) φ
    exact ⟨j, g, hg⟩

end CategoryTheory

