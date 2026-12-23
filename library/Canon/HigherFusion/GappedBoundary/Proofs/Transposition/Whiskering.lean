/-
Whiskering along compositions of arrow spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Witness
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Vertical

/-!
# Whiskering along compositions of arrow spaces

A composition of arrow spaces is a pair span with a third leg. With one variable held at a fixed
arrow it gives a whiskering functor on homotopy categories of arrows. Whiskerings commute with
composition, may be exchanged with each other and compose along associative compositions.

* `HigherFusion.CompSpan`, `CompSpan.Assoc`: compositions and their associativity, with opposites.
* `HigherFusion.CompSpan.whiskerFst`: whiskering.
* `HigherFusion.CompSpan.nonempty_whiskerFst_compLeft`, `nonempty_whiskerFst_exchange`,
  `nonempty_whiskerFst_assoc`, `nonempty_comp_idHom`, `nonempty_whiskerFst_self`: the laws.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Span

variable {n : ℕ} {P A B : NUpleSimplicialSpace.{v} n} {α : P ⟶ A} {β : P ⟶ B}

/-- A pair span with its legs exchanged is a pair span. -/
theorem isPairSpan_swap (h : IsPairSpan α β) : IsPairSpan β α :=
  ⟨h.segal, h.snd_complete, h.fst_complete, fun k => by
    have e : (lift β α).app k = (lift α β).app k ≫ (β_ (A.obj k) (B.obj k)).hom := by
      have hf : (lift α β).app k = lift (α.app k) (β.app k) := rfl
      have hs : (lift β α).app k = lift (β.app k) (α.app k) := rfl
      rw [hf, hs]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    have : IsIso (β_ (A.obj k) (B.obj k)).hom := Iso.isIso_hom _
    rw [e]
    exact (h.weak k).comp (isWeakEquivalence_of_isIso (β_ (A.obj k) (B.obj k)).hom)⟩

variable {E T P₃ P₀ : NUpleSimplicialSpace.{v} n} {α₃ : P₃ ⟶ A} {β₃ : P₃ ⟶ B} {α₀ : P₀ ⟶ B}
  {β₀ : P₀ ⟶ E} {p₃ : T ⟶ P₃} {p₀ : T ⟶ P₀}

/-- Triples that are pairs of a first arrow and a last composable pair are pairs of a first
composable pair and a last arrow. -/
theorem isPairSpan_last (h₃ : IsPairSpan α₃ β₃) (h₀ : IsPairSpan α₀ β₀)
    (hT : IsPairSpan (p₃ ≫ α₃) p₀) (e₀₃ : p₀ ≫ α₀ = p₃ ≫ β₃)
    (hP : IsCompleteNFoldSegal P₃) : IsPairSpan p₃ (p₀ ≫ β₀) :=
  ⟨hT.segal, hP, h₀.snd_complete, fun k => by
    have h₁ := (hT.weak k).comp
      (isWeakEquivalence_tensorHom (isWeakEquivalence_id (A.obj k)) (h₀.weak k))
    have h₂ := h₁.comp (isWeakEquivalence_of_isIso (α_ (A.obj k) (B.obj k) (E.obj k)).inv)
    have h₃' := isWeakEquivalence_tensorHom (h₃.weak k) (isWeakEquivalence_id (E.obj k))
    refine IsWeakEquivalence.of_comp_right h₃' ?_
    have e : (lift p₃ (p₀ ≫ β₀)).app k ≫ ((lift α₃ β₃).app k ⊗ₘ 𝟙 (E.obj k)) =
        ((lift (p₃ ≫ α₃) p₀).app k ≫ (𝟙 (A.obj k) ⊗ₘ (lift α₀ β₀).app k)) ≫
          (α_ (A.obj k) (B.obj k) (E.obj k)).inv := by
      have e' : p₀.app k ≫ α₀.app k = p₃.app k ≫ β₃.app k :=
        congrArg (fun q => q.app k) e₀₃
      have l₁ : (lift p₃ (p₀ ≫ β₀)).app k = lift (p₃.app k) (p₀.app k ≫ β₀.app k) := rfl
      have l₂ : (lift α₃ β₃).app k = lift (α₃.app k) (β₃.app k) := rfl
      have l₃ : (lift α₀ β₀).app k = lift (α₀.app k) (β₀.app k) := rfl
      have l₄ : (lift (p₃ ≫ α₃) p₀).app k = lift (p₃.app k ≫ α₃.app k) (p₀.app k) := rfl
      rw [l₁, l₂, l₃, l₄]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [e']
      · simp
    rw [e]
    exact h₂⟩

end Span

variable {n : ℕ}

/-- A composition of arrows of two spaces in a third. -/
structure CompSpan (A B D : NUpleSimplicialSpace.{v} (n + 2)) : Type (v + 1) where
  /-- The space of composable pairs. -/
  apex : NUpleSimplicialSpace.{v} (n + 2)
  /-- The first of a pair. -/
  first : apex ⟶ A
  /-- The second of a pair. -/
  second : apex ⟶ B
  /-- The composite of a pair. -/
  third : apex ⟶ D
  /-- The apex is the pairs. -/
  isPairSpan : IsPairSpan first second

namespace CompSpan

variable {A B D E AB BE : NUpleSimplicialSpace.{v} (n + 2)}

/-- The opposite composition. -/
@[simps apex first second third]
def swap (s : CompSpan A B D) : CompSpan B A D :=
  ⟨s.apex, s.second, s.first, s.third, isPairSpan_swap s.isPairSpan⟩

/-- Composable pairs over three objects. -/
abbrev Point (s : CompSpan A B D) (a : A.Obj) (b : B.Obj) (d : D.Obj) :=
  SpanPoint s.first s.second s.third a b d

variable {s : CompSpan A B D} {a a' a'' : A.Obj} {b b' b'' : B.Obj} {d d' d'' : D.Obj}

/-- A composable pair in the opposite order. -/
def Point.swap (τ : s.Point a b d) : s.swap.Point b a d :=
  ⟨τ.pt, τ.snd_eq, τ.fst_eq, τ.third_eq⟩

variable (s)

/-- The composite of two arrows between composable pairs. -/
abbrev comp (τ : s.Point a b d) (τ' : s.Point a' b' d') :
    hoCat (A.homSpace a a') × hoCat (B.homSpace b b') ⥤ hoCat (D.homSpace d d') :=
  arrowComp s.isPairSpan τ τ'

/-- Whiskering by a fixed first arrow. -/
def whiskerFst (τ : s.Point a b d) (τ' : s.Point a' b' d') (k : hoCat (A.homSpace a a')) :
    hoCat (B.homSpace b b') ⥤ hoCat (D.homSpace d d') :=
  Prod.sectR k _ ⋙ s.comp τ τ'

/-- The composite in the opposite order. -/
theorem nonempty_comp_swap (τ : s.Point a b d) (τ' : s.Point a' b' d') :
    Nonempty (s.swap.comp τ.swap τ'.swap ≅ CategoryTheory.Prod.swap _ _ ⋙ s.comp τ τ') := by
  let h := isPairSpan_homSpaceMapOfEq s.isPairSpan τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq
  let h' := isPairSpan_homSpaceMapOfEq s.swap.isPairSpan τ.snd_eq τ'.snd_eq τ.fst_eq τ'.fst_eq
  have : (Functor.prod' (hoCat.map (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq))
      (hoCat.map (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq))).IsEquivalence := h'.isEquivalence
  exact ⟨isoOfPrecomp
    (Functor.prod' (hoCat.map (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq))
      (hoCat.map (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq)))
    (spanCompIso h' (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) ≪≫
      (spanCompIso h (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq)).symm)⟩

/-- Two arrows with invertible classes compose to one with invertible class. -/
theorem isIso_homMk_comp (τ : s.Point a b d) (τ' : s.Point a' b' d')
    {k : hoCat (A.homSpace a a')} {l : hoCat (B.homSpace b b')} (hk : IsIso (hoCat.homMk k.as))
    (hl : IsIso (hoCat.homMk l.as)) :
    IsIso (hoCat.homMk ((s.comp τ τ').obj (k, l)).as) := by
  have key : ∀ {x x' : A.Obj} {y y' : B.Obj} {z z' : D.Obj} (σ : s.Point x y z)
      (σ' : s.Point x' y' z') (u : (s.apex.homSpace σ.pt σ'.pt).Obj),
      IsIso (hoCat.homMk (objMap (homSpaceMapOfEq s.first σ.fst_eq σ'.fst_eq) u)) →
      IsIso (hoCat.homMk (objMap (homSpaceMapOfEq s.second σ.snd_eq σ'.snd_eq) u)) →
      IsIso (hoCat.homMk (objMap (homSpaceMapOfEq s.third σ.third_eq σ'.third_eq) u)) := by
    rintro _ _ _ _ _ _ ⟨t, rfl, rfl, rfl⟩ ⟨t', rfl, rfl, rfl⟩ u hu hu'
    rw [homSpaceMapOfEq_rfl, ← hoCat.map_map_homMk] at hu hu' ⊢
    have := s.isPairSpan.isEquivalence
    have : IsIso ((Functor.prod' (hoCat.map s.first) (hoCat.map s.second)).map
        (hoCat.homMk u)) := (isIso_prod_iff _ _).2 ⟨hu, hu'⟩
    have := isIso_of_reflects_iso (hoCat.homMk u)
      (Functor.prod' (hoCat.map s.first) (hoCat.map s.second))
    exact Functor.map_isIso (hoCat.map s.third) (hoCat.homMk u)
  obtain ⟨u, hu, hu', e⟩ := exists_witness_arrowComp s.isPairSpan τ τ' k l
  rw [← e]
  exact key τ τ' u (hu ▸ hk) (hu' ▸ hl)

/-- Whiskerings at isomorphic arrows are isomorphic. -/
theorem nonempty_whiskerFst_congr (τ : s.Point a b d) (τ' : s.Point a' b' d')
    {k k' : hoCat (A.homSpace a a')} (i : k ≅ k') :
    Nonempty (s.whiskerFst τ τ' k ≅ s.whiskerFst τ τ' k') :=
  ⟨NatIso.ofComponents (fun l => (s.comp τ τ').mapIso (i.prod (Iso.refl l))) fun f => by
    refine ((s.comp τ τ').map_comp _ _).symm.trans
      ((congrArg (s.comp τ τ').map ?_).trans ((s.comp τ τ').map_comp _ _))
    exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable (hD : IsCompleteNFoldSegal D)

/-- A whiskering after another is a whiskering of a composite. -/
theorem nonempty_whiskerFst_prod (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (τ'' : s.Point a'' b'' d'') {k : hoCat (A.homSpace a a')} {k' : hoCat (A.homSpace a' a'')}
    {k'' : hoCat (A.homSpace a a'')}
    (i : (compFunctor s.isPairSpan.fst_complete a a' a'').obj (k, k') ≅ k'') :
    Nonempty ((s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k') ⋙ compFunctor hD d d' d'' ≅
      compFunctor s.isPairSpan.snd_complete b b' b'' ⋙ s.whiskerFst τ τ'' k'') := by
  obtain ⟨I⟩ := nonempty_arrowComp_interchange s.isPairSpan hD τ τ' τ''
  let C := s.comp τ τ''
  let S := (Prod.sectR k (hoCat (B.homSpace b b'))).prod (Prod.sectR k' (hoCat (B.homSpace b' b'')))
  refine ⟨(NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      (s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k') ⋙ compFunctor hD d d' d'' ≅
        S ⋙ (s.comp τ τ').prod (s.comp τ' τ'') ⋙ compFunctor hD d d' d'') ≪≫
    Functor.isoWhiskerLeft S I ≪≫
    NatIso.ofComponents (fun p => C.mapIso (i.prod (Iso.refl _))) fun {p q} f => ?_⟩
  refine (C.map_comp _ _).symm.trans ((congrArg C.map ?_).trans (C.map_comp _ _))
  refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact (congrArg (· ≫ i.hom) ((compFunctor s.isPairSpan.fst_complete a a' a'').map_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Composition with a fixed arrow first, after whiskering. -/
theorem nonempty_whiskerFst_compLeft (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (τ'' : s.Point a'' b'' d'') {k : hoCat (A.homSpace a a')} {k' : hoCat (A.homSpace a' a'')}
    {k'' : hoCat (A.homSpace a a'')}
    (i : (compFunctor s.isPairSpan.fst_complete a a' a'').obj (k, k') ≅ k'')
    (l : hoCat (B.homSpace b b')) :
    Nonempty (s.whiskerFst τ' τ'' k' ⋙ Prod.sectR ((s.comp τ τ').obj (k, l)) _ ⋙
        compFunctor hD d d' d'' ≅
      (Prod.sectR l _ ⋙ compFunctor s.isPairSpan.snd_complete b b' b'') ⋙
        s.whiskerFst τ τ'' k'') := by
  obtain ⟨I⟩ := nonempty_whiskerFst_prod s hD τ τ' τ'' i
  exact ⟨(NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hD d d' d'').map
        (Prod.ext ((s.whiskerFst τ τ' k).map_id l).symm rfl) :
      s.whiskerFst τ' τ'' k' ⋙ Prod.sectR ((s.comp τ τ').obj (k, l)) _ ⋙
          compFunctor hD d d' d'' ≅
        Prod.sectR l _ ⋙ (s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k') ⋙
          compFunctor hD d d' d'') ≪≫
    Functor.isoWhiskerLeft (Prod.sectR l _) I⟩

/-- Composition with a fixed arrow last, after whiskering. -/
theorem nonempty_whiskerFst_compRight (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (τ'' : s.Point a'' b'' d'') {k : hoCat (A.homSpace a a')} {k' : hoCat (A.homSpace a' a'')}
    {k'' : hoCat (A.homSpace a a'')}
    (i : (compFunctor s.isPairSpan.fst_complete a a' a'').obj (k, k') ≅ k'')
    (l : hoCat (B.homSpace b' b'')) :
    Nonempty (s.whiskerFst τ τ' k ⋙ Prod.sectL _ ((s.comp τ' τ'').obj (k', l)) ⋙
        compFunctor hD d d' d'' ≅
      (Prod.sectL _ l ⋙ compFunctor s.isPairSpan.snd_complete b b' b'') ⋙
        s.whiskerFst τ τ'' k'') := by
  obtain ⟨I⟩ := nonempty_whiskerFst_prod s hD τ τ' τ'' i
  exact ⟨(NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hD d d' d'').map
        (Prod.ext rfl ((s.whiskerFst τ' τ'' k').map_id l).symm) :
      s.whiskerFst τ τ' k ⋙ Prod.sectL _ ((s.comp τ' τ'').obj (k', l)) ⋙
          compFunctor hD d d' d'' ≅
        Prod.sectL _ l ⋙ (s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k') ⋙
          compFunctor hD d d' d'') ≪≫
    Functor.isoWhiskerLeft (Prod.sectL _ l) I⟩

/-- **Exchange.** Two factorisations of an arrow exchange its whiskerings. -/
theorem nonempty_whiskerFst_exchange {a₁ a₂ : A.Obj} {d₁ d₂ : D.Obj} (τ : s.Point a b d)
    (τ₁ : s.Point a₁ b d₁) (τ₂ : s.Point a₂ b' d₂) (τ' : s.Point a' b' d')
    {k₁ : hoCat (A.homSpace a a₁)} {k₁' : hoCat (A.homSpace a₁ a')}
    {k₂ : hoCat (A.homSpace a a₂)} {k₂' : hoCat (A.homSpace a₂ a')}
    {k : hoCat (A.homSpace a a')}
    (i₁ : (compFunctor s.isPairSpan.fst_complete a a₁ a').obj (k₁, k₁') ≅ k)
    (i₂ : (compFunctor s.isPairSpan.fst_complete a a₂ a').obj (k₂, k₂') ≅ k) :
    Nonempty (s.whiskerFst τ₁ τ' k₁' ⋙
        Prod.sectR ((s.comp τ τ₁).obj (k₁, hoCat.mk (B.idHom b))) _ ⋙ compFunctor hD d d₁ d' ≅
      s.whiskerFst τ τ₂ k₂ ⋙
        Prod.sectL _ ((s.comp τ₂ τ').obj (k₂', hoCat.mk (B.idHom b'))) ⋙
          compFunctor hD d d₂ d') := by
  obtain ⟨I₁⟩ := nonempty_whiskerFst_compLeft s hD τ τ₁ τ' i₁ (hoCat.mk (B.idHom b))
  obtain ⟨I₂⟩ := nonempty_whiskerFst_compRight s hD τ τ₂ τ' i₂ (hoCat.mk (B.idHom b'))
  obtain ⟨u₁⟩ := nonempty_compFunctor_leftUnit s.isPairSpan.snd_complete (a := b) (b := b')
  obtain ⟨u₂⟩ := nonempty_compFunctor_rightUnit s.isPairSpan.snd_complete (a := b) (b := b')
  exact ⟨I₁ ≪≫ Functor.isoWhiskerRight (u₁ ≪≫ u₂.symm) _ ≪≫ I₂.symm⟩

include hD in
/-- Identities compose to an identity, between equal pairs. -/
theorem nonempty_comp_idHom (τ : s.Point a b d) :
    Nonempty ((s.comp τ τ).obj (hoCat.mk (A.idHom a), hoCat.mk (B.idHom b)) ≅
      hoCat.mk (D.idHom d)) := by
  have hone : IsIso (hoCat.homMk (A.idHom a)) := by
    rw [hoCat.homMk_idHom]
    infer_instance
  have hone' : IsIso (hoCat.homMk (B.idHom b)) := by
    rw [hoCat.homMk_idHom]
    infer_instance
  let o := (s.comp τ τ).obj (hoCat.mk (A.idHom a), hoCat.mk (B.idHom b))
  obtain ⟨u⟩ := nonempty_compFunctor_leftUnit s.isPairSpan.fst_complete (a := a) (b := a)
  obtain ⟨v⟩ := nonempty_compFunctor_leftUnit s.isPairSpan.snd_complete (a := b) (b := b)
  obtain ⟨I⟩ := nonempty_whiskerFst_prod s hD τ τ τ (u.app (hoCat.mk (A.idHom a)))
  have ho : hoCat.homMk o.as ≫ hoCat.homMk o.as = hoCat.homMk o.as := by
    rw [← homMk_compFunctor_obj hD]
    exact homMk_eq_of_iso hD (I.app (hoCat.mk (B.idHom b), hoCat.mk (B.idHom b)) ≪≫
      (s.whiskerFst τ τ _).mapIso (v.app _))
  have : IsIso (hoCat.homMk o.as) := isIso_homMk_comp s τ τ hone hone'
  exact nonempty_iso_of_homMk_eq hD (Eq.trans ((cancel_epi (hoCat.homMk o.as)).1
    (ho.trans (Category.comp_id _).symm)) (hoCat.homMk_idHom d).symm)

/-- Whiskering by an identity between equal pairs is the identity, if whiskering by some
invertible arrow between them is. -/
theorem nonempty_whiskerFst_self {s : CompSpan A B B} (τ : s.Point a b b)
    {k : (A.homSpace a a).Obj} (hk : IsIso (hoCat.homMk k))
    (i : s.whiskerFst τ τ (hoCat.mk k) ≅ 𝟭 _) :
    Nonempty (s.whiskerFst τ τ (hoCat.mk (A.idHom a)) ≅ 𝟭 _) := by
  have hA := s.isPairSpan.fst_complete
  have hB := s.isPairSpan.snd_complete
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (inv (hoCat.homMk k))
  obtain ⟨e⟩ := nonempty_iso_of_homMk_eq hA (a := ((compFunctor hA a a a).obj
      (hoCat.mk k, hoCat.mk k')).as) (a' := A.idHom a)
    ((homMk_compFunctor_obj hA (hoCat.mk k) (hoCat.mk k')).trans
      ((congrArg (hoCat.homMk k ≫ ·) hk').trans
        ((IsIso.hom_inv_id _).trans (hoCat.homMk_idHom a).symm)))
  let j := (s.comp τ τ).obj (hoCat.mk k', hoCat.mk (B.idHom b))
  obtain ⟨I⟩ := nonempty_whiskerFst_compRight s hB τ τ τ e (hoCat.mk (B.idHom b))
  obtain ⟨u⟩ := nonempty_compFunctor_rightUnit hB (a := b) (b := b)
  obtain ⟨v⟩ := nonempty_compFunctor_leftUnit hB (a := b) (b := b)
  let P : s.whiskerFst τ τ (hoCat.mk (A.idHom a)) ≅ Prod.sectL _ j ⋙ compFunctor hB b b b :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight u.symm _ ≪≫ I.symm ≪≫
      Functor.isoWhiskerRight i _ ≪≫ Functor.leftUnitor _
  let Q : _ ≅ j := P.app (hoCat.mk (B.idHom b)) ≪≫ v.app j
  obtain ⟨o⟩ := nonempty_comp_idHom s hB τ
  let w : j ≅ hoCat.mk (B.idHom b) := Q.symm ≪≫ o
  exact ⟨P ≪≫ Functor.isoWhiskerRight
    (NatIso.ofComponents (fun p => (Iso.refl p).prod w) fun f => Prod.ext
      ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)) _ ≪≫ u⟩

/-- Associativity of compositions. -/
structure Assoc (s₃ : CompSpan A B AB) (s₂ : CompSpan A BE D) (s₁ : CompSpan AB E D)
    (s₀ : CompSpan B E BE) : Type (v + 1) where
  /-- The space of composable triples. -/
  apex : NUpleSimplicialSpace.{v} (n + 2)
  /-- The first two of a triple. -/
  face₃ : apex ⟶ s₃.apex
  /-- The first and the composite of the others. -/
  face₂ : apex ⟶ s₂.apex
  /-- The composite of the first two and the last. -/
  face₁ : apex ⟶ s₁.apex
  /-- The last two of a triple. -/
  face₀ : apex ⟶ s₀.apex
  /-- The apex is the triples. -/
  isPairSpan : IsPairSpan (face₃ ≫ s₃.first) face₀
  first_eq : face₃ ≫ s₃.first = face₂ ≫ s₂.first
  right_eq : face₀ ≫ s₀.third = face₂ ≫ s₂.second
  second_eq : face₀ ≫ s₀.first = face₃ ≫ s₃.second
  left_eq : face₃ ≫ s₃.third = face₁ ≫ s₁.first
  last_eq : face₀ ≫ s₀.second = face₁ ≫ s₁.second
  total_eq : face₁ ≫ s₁.third = face₂ ≫ s₂.third

variable {s₃ : CompSpan A B AB} {s₂ : CompSpan A BE D} {s₁ : CompSpan AB E D}
  {s₀ : CompSpan B E BE}

/-- Associativity of the opposite compositions. -/
def Assoc.swap (T : Assoc s₃ s₂ s₁ s₀) : Assoc s₀.swap s₁.swap s₂.swap s₃.swap where
  apex := T.apex
  face₃ := T.face₀
  face₂ := T.face₁
  face₁ := T.face₂
  face₀ := T.face₃
  isPairSpan := isPairSpan_swap (isPairSpan_last s₃.isPairSpan s₀.isPairSpan T.isPairSpan
    T.second_eq (isCompleteNFoldSegal_apex s₃.isPairSpan))
  first_eq := T.last_eq
  right_eq := T.left_eq
  second_eq := T.second_eq.symm
  left_eq := T.right_eq
  last_eq := T.first_eq
  total_eq := T.total_eq.symm

/-- A composite of two whiskerings along associative compositions is a whiskering. -/
theorem nonempty_whiskerFst_assoc (T : Assoc s₃ s₂ s₁ s₀) {e e' : E.Obj} {ab ab' : AB.Obj}
    {be be' : BE.Obj} (t t' : T.apex.Obj) (τ₃ : s₃.Point a b ab) (τ₃' : s₃.Point a' b' ab')
    (τ₂ : s₂.Point a be d) (τ₂' : s₂.Point a' be' d') (τ₁ : s₁.Point ab e d)
    (τ₁' : s₁.Point ab' e' d') (τ₀ : s₀.Point b e be) (τ₀' : s₀.Point b' e' be')
    (k₃ : objMap T.face₃ t = τ₃.pt) (k₃' : objMap T.face₃ t' = τ₃'.pt)
    (k₂ : objMap T.face₂ t = τ₂.pt) (k₂' : objMap T.face₂ t' = τ₂'.pt)
    (k₁ : objMap T.face₁ t = τ₁.pt) (k₁' : objMap T.face₁ t' = τ₁'.pt)
    (k₀ : objMap T.face₀ t = τ₀.pt) (k₀' : objMap T.face₀ t' = τ₀'.pt)
    {k : hoCat (A.homSpace a a')} {l : hoCat (B.homSpace b b')}
    {m : hoCat (AB.homSpace ab ab')} (i : (s₃.comp τ₃ τ₃').obj (k, l) ≅ m) :
    Nonempty (s₀.whiskerFst τ₀ τ₀' l ⋙ s₂.whiskerFst τ₂ τ₂' k ≅
      s₁.whiskerFst τ₁ τ₁' m) := by
  obtain ⟨I⟩ := nonempty_arrowComp_assoc s₃.isPairSpan s₂.isPairSpan s₁.isPairSpan s₀.isPairSpan
    T.isPairSpan T.first_eq T.right_eq T.second_eq T.left_eq T.last_eq T.total_eq t t' τ₃ τ₃' τ₂
    τ₂' τ₁ τ₁' τ₀ τ₀' k₃ k₃' k₂ k₂' k₁ k₁' k₀ k₀'
  let C := s₁.comp τ₁ τ₁'
  let S : hoCat (E.homSpace e e') ⥤
      hoCat (A.homSpace a a') × hoCat (B.homSpace b b') × hoCat (E.homSpace e e') :=
    Prod.sectR l _ ⋙ Prod.sectR k _
  refine ⟨(NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      s₀.whiskerFst τ₀ τ₀' l ⋙ s₂.whiskerFst τ₂ τ₂' k ≅
        S ⋙ (𝟭 _).prod (s₀.comp τ₀ τ₀') ⋙ s₂.comp τ₂ τ₂') ≪≫
    Functor.isoWhiskerLeft S I ≪≫
    NatIso.ofComponents (fun p => C.mapIso (i.prod (Iso.refl _))) fun {p q} f => ?_⟩
  refine (C.map_comp _ _).symm.trans ((congrArg C.map ?_).trans (C.map_comp _ _))
  refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact (congrArg (· ≫ i.hom) ((s₃.comp τ₃ τ₃').map_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end CompSpan

end HigherFusion

end
