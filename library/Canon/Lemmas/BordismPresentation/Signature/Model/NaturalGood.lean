/-
The naturality cells of the associator and of the braiding are good.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.SquareGood

/-!
# The naturality cells of the associator and of the braiding are good

The bounding 3-manifolds of `(f ⊗ g) ⊗ h` and `f ⊗ (g ⊗ h)` consist of those of `f`, `g` and `h`,
and those of `f ⊗ g` and `g ⊗ f` of those of `f` and `g`.  So the maps of surfaces which carry each
piece onto the same piece are fillable over the maps which match the bounding surfaces of the
ends, and the diffeomorphisms of the naturality cells agree with them away from the collars.

## Main results

* `exists_isFillable_swap`, `exists_isFillable_regroup`.
* `isGoodCell_assocNat`, `isGoodCell_braidingNat`: with the inverses.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff
open Set Function Topology Manifold BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

section Summands

variable {A B A' B' A'' B'' : Obj}

/-- The boundary point of the disjoint union over a point of a summand is that of the summand. -/
theorem boundaryRelated_summands {f : Hom A B} {g : Hom A' B'} {h : Hom A'' B''} {s₁ s₂ t₁ t₂}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ k₂} (hh : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    BoundaryRelated f h s₁ t₁ j₁ (fun a b => k₁ a = b) ∧
      BoundaryRelated g h s₂ t₂ j₂ fun a b => k₂ a = b := by
  obtain ⟨-, -, -, uS₁, uS₂, uI₁, uI₂, uO₁, uO₂, -⟩ := hh
  exact ⟨⟨fun p => (uI₁ _ p).symm, fun p => (uS₁ _ p).symm, fun p => (uO₁ _ p).symm⟩,
    fun p => (uI₂ _ p).symm, fun p => (uS₂ _ p).symm, fun p => (uO₂ _ p).symm⟩

/-- A boundary relation is carried along equal maps and implied relations. -/
theorem BoundaryRelated.congr {f : Hom A B} {g : Hom A' B'} {Φ Φ' Ψ Ψ' ψ ψ'}
    {R R' : f.bounding.carrier → g.bounding.carrier → Prop} (h : BoundaryRelated f g Φ Ψ ψ R)
    (hΦ : ∀ p, Φ' p = Φ p) (hΨ : ∀ p, Ψ' p = Ψ p) (hψ : ∀ p, ψ' p = ψ p)
    (hR : ∀ a b, R a b → R' a b) : BoundaryRelated f g Φ' Ψ' ψ' R' :=
  ⟨fun p => hΦ p ▸ hR _ _ (h.1 p), fun p => hψ p ▸ hR _ _ (h.2.1 p),
    fun p => hΨ p ▸ hR _ _ (h.2.2 p)⟩

/-- The inclusion of a summand of a summand. -/
theorem BoundaryRelated.comp {f : Hom A B} {g : Hom A' B'} {h : Hom A'' B''} {Φ Ψ ψ Φ' Ψ' ψ'}
    {r : f.bounding.carrier → g.bounding.carrier} {r' : g.bounding.carrier → h.bounding.carrier}
    (h₁ : BoundaryRelated f g Φ Ψ ψ fun a b => r a = b)
    (h₂ : BoundaryRelated g h Φ' Ψ' ψ' fun a b => r' a = b) :
    BoundaryRelated f h (Φ' ∘ Φ) (Ψ' ∘ Ψ) (ψ' ∘ ψ) fun a b => r' (r a) = b :=
  ⟨fun p => (congrArg r' (h₁.1 p)).trans (h₂.1 _),
    fun p => (congrArg r' (h₁.2.1 p)).trans (h₂.2.1 _),
    fun p => (congrArg r' (h₁.2.2 p)).trans (h₂.2.2 _)⟩

/-- A boundary relation holds for a disjoint union when it holds for the two summands. -/
theorem boundaryRelated_of_isDisjointUnion {A₂ B₂ : Obj} {f : Hom A B} {g : Hom A' B'}
    {h : Hom A'' B''} {k : Hom A₂ B₂} {s₁ s₂ t₁ t₂}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ k₂} (hh : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) {Φ Ψ ψ}
    {R : h.bounding.carrier → k.bounding.carrier → Prop}
    (hf : BoundaryRelated f k (Φ ∘ s₁) (Ψ ∘ t₁) (ψ ∘ j₁) fun a b => R (k₁ a) b)
    (hg : BoundaryRelated g k (Φ ∘ s₂) (Ψ ∘ t₂) (ψ ∘ j₂) fun a b => R (k₂ a) b) :
    BoundaryRelated h k Φ Ψ ψ R := by
  obtain ⟨⟨hs, ht⟩, hS, -, uS₁, uS₂, uI₁, uI₂, uO₁, uO₂, -⟩ := hh
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rcases hs.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (congrArg (R · _) (uI₁ _ q)).mpr (hf.1 q)
    · exact (congrArg (R · _) (uI₂ _ q)).mpr (hg.1 q)
  · rcases hS.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (congrArg (R · _) (uS₁ _ q)).mpr (hf.2.1 q)
    · exact (congrArg (R · _) (uS₂ _ q)).mpr (hg.2.1 q)
  · rcases ht.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (congrArg (R · _) (uO₁ _ q)).mpr (hf.2.2 q)
    · exact (congrArg (R · _) (uO₂ _ q)).mpr (hg.2.2 q)

/-- Maps of the surfaces of two summands are one map of that of the disjoint union. -/
theorem exists_surfaceMap_of_isDisjointUnion {f : Hom A B} {g : Hom A' B'} {h : Hom A'' B''}
    {s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂} (hh : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) {T : Type}
    (u : f.bordism.carrier → T) (v : g.bordism.carrier → T) :
    ∃ w : h.bordism.carrier → T, (∀ p, w (j₁ p) = u p) ∧ ∀ q, w (j₂ q) = v q := by
  obtain ⟨⟨i₁, i₂⟩, hc, -⟩ := hh.2.1
  have : ∀ x, ∃ y, (∀ p, j₁ p = x → y = u p) ∧ ∀ q, j₂ q = x → y = v q := by
    intro x
    rcases hc.sup_eq_top.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨u p, fun _ e => congrArg u (i₁ e).symm,
        fun q e => (Set.disjoint_left.1 hc.disjoint ⟨p, rfl⟩ ⟨q, e⟩).elim⟩
    · exact ⟨v q, fun p e => (Set.disjoint_left.1 hc.disjoint ⟨p, e⟩ ⟨q, rfl⟩).elim,
        fun _ e => congrArg v (i₂ e).symm⟩
  choose w hw using this
  exact ⟨w, fun p => (hw _).1 p rfl, fun q => (hw _).2 q rfl⟩

/-- **The swap of two summands is fillable.** -/
theorem exists_isFillable_swap {A₂ B₂ : Obj} {f : Hom A B} {g : Hom A' B'} {h : Hom A'' B''}
    {k : Hom A₂ B₂} {s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂}
    (hh : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) {s₁' s₂' t₁' t₂' j₁' j₂' k₁' k₂'}
    (hk : g.IsDisjointUnion f k s₁' s₂' t₁' t₂' j₁' j₂' k₁' k₂')
    {Φ : A''.bounding.carrier → A₂.bounding.carrier} (hΦ : IsSummandSwap s₁ s₂ s₁' s₂' Φ)
    {Ψ : B''.bounding.carrier → B₂.bounding.carrier} (hΨ : IsSummandSwap t₁ t₂ t₁' t₂' Ψ) :
    ∃ ψ, IsFillable h k Φ Ψ ψ ∧ (∀ p, ψ (j₁ p) = j₂' p) ∧ ∀ q, ψ (j₂ q) = j₁' q := by
  obtain ⟨ψ, ψ₁, ψ₂⟩ := exists_surfaceMap_of_isDisjointUnion hh j₂' j₁'
  obtain ⟨⟨-, -, l₁, l₂⟩, ⟨-, -, l₁', l₂'⟩⟩ := hh.2.2.1, hk.2.2.1
  obtain ⟨r, hr, r₁, r₂⟩ := exists_boundingMap_of_isDisjointUnion hh
    l₂'.1.contMDiff.continuous l₁'.1.contMDiff.continuous
  obtain ⟨r', hr', r₁', r₂'⟩ := exists_boundingMap_of_isDisjointUnion hk
    l₂.1.contMDiff.continuous l₁.1.contMDiff.continuous
  obtain ⟨bg, bf⟩ := boundaryRelated_summands hk
  refine ⟨ψ, ⟨⟨r, hr, boundaryRelated_of_isDisjointUnion hh
      (bf.congr hΦ.1 hΨ.1 ψ₁ fun a b e => (r₁ a).trans e)
      (bg.congr hΦ.2 hΨ.2 ψ₂ fun a b e => (r₂ a).trans e)⟩,
    r', hr', boundaryRelated_of_isDisjointUnion hh
      (bf.congr hΦ.1 hΨ.1 ψ₁ fun a b e => e ▸ r₂' a)
      (bg.congr hΦ.2 hΨ.2 ψ₂ fun a b e => e ▸ r₁' a)⟩, ψ₁, ψ₂⟩

/-- **The regrouping of three summands is fillable.** -/
theorem exists_isFillable_regroup {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : Obj} {f : Hom A B} {g : Hom A' B'}
    {h : Hom A'' B''} {fg : Hom A₀ B₀} {gh : Hom A₁ B₁} {l : Hom A₂ B₂} {r : Hom A₃ B₃}
    {a₁ a₂ b₁ b₂ i₁ i₂ m₁ m₂} (hfg : f.IsDisjointUnion g fg a₁ a₂ b₁ b₂ i₁ i₂ m₁ m₂)
    {a₁' a₂' b₁' b₂' i₁' i₂' m₁' m₂'}
    (hl : fg.IsDisjointUnion h l a₁' a₂' b₁' b₂' i₁' i₂' m₁' m₂')
    {c₁ c₂ d₁ d₂ j₁ j₂ n₁ n₂} (hgh : g.IsDisjointUnion h gh c₁ c₂ d₁ d₂ j₁ j₂ n₁ n₂)
    {c₁' c₂' d₁' d₂' j₁' j₂' n₁' n₂'}
    (hr : f.IsDisjointUnion gh r c₁' c₂' d₁' d₂' j₁' j₂' n₁' n₂')
    {Φ : A₂.bounding.carrier → A₃.bounding.carrier}
    (hΦ : IsSummandMatch (a₁' ∘ a₁) (a₁' ∘ a₂) a₂' c₁' (c₂' ∘ c₁) (c₂' ∘ c₂) Φ)
    {Ψ : B₂.bounding.carrier → B₃.bounding.carrier}
    (hΨ : IsSummandMatch (b₁' ∘ b₁) (b₁' ∘ b₂) b₂' d₁' (d₂' ∘ d₁) (d₂' ∘ d₂) Ψ) :
    ∃ ψ, IsFillable l r Φ Ψ ψ ∧ (∀ p, ψ (i₁' (i₁ p)) = j₁' p) ∧
      (∀ p, ψ (i₁' (i₂ p)) = j₂' (j₁ p)) ∧ ∀ p, ψ (i₂' p) = j₂' (j₂ p) := by
  obtain ⟨χ, χ₁, χ₂⟩ := exists_surfaceMap_of_isDisjointUnion hfg j₁' (j₂' ∘ j₁)
  obtain ⟨ψ, ψ₁, ψ₂⟩ := exists_surfaceMap_of_isDisjointUnion hl χ (j₂' ∘ j₂)
  obtain ⟨-, -, lf, lg⟩ := hfg.2.2.1
  obtain ⟨-, -, lfg, lh⟩ := hl.2.2.1
  obtain ⟨-, -, kg, kh⟩ := hgh.2.2.1
  obtain ⟨-, -, kf, kgh⟩ := hr.2.2.1
  obtain ⟨u, hu, u₁, u₂⟩ := exists_boundingMap_of_isDisjointUnion hfg
    kf.1.contMDiff.continuous (kgh.1.contMDiff.continuous.comp kg.1.contMDiff.continuous)
  obtain ⟨w, hw, w₁, w₂⟩ := exists_boundingMap_of_isDisjointUnion hl hu
    (kgh.1.contMDiff.continuous.comp kh.1.contMDiff.continuous)
  obtain ⟨u', hu', u₁', u₂'⟩ := exists_boundingMap_of_isDisjointUnion hgh
    (lfg.1.contMDiff.continuous.comp lg.1.contMDiff.continuous) lh.1.contMDiff.continuous
  obtain ⟨w', hw', w₁', w₂'⟩ := exists_boundingMap_of_isDisjointUnion hr
    (lfg.1.contMDiff.continuous.comp lf.1.contMDiff.continuous) hu'
  obtain ⟨bg, bh⟩ := boundaryRelated_summands hgh
  obtain ⟨bf, bgh⟩ := boundaryRelated_summands hr
  have e₁ : ∀ p, ψ (i₁' (i₁ p)) = j₁' p := fun p => (ψ₁ _).trans (χ₁ p)
  have e₂ : ∀ p, ψ (i₁' (i₂ p)) = j₂' (j₁ p) := fun p => (ψ₁ _).trans (χ₂ p)
  refine ⟨ψ, ⟨⟨w, hw, boundaryRelated_of_isDisjointUnion hl
      (boundaryRelated_of_isDisjointUnion hfg
        (bf.congr hΦ.1 hΨ.1 e₁ fun a b e => ((w₁ _).trans (u₁ a)).trans e)
        ((bg.comp bgh).congr hΦ.2.1 hΨ.2.1 e₂ fun a b e => ((w₁ _).trans (u₂ a)).trans e))
      ((bh.comp bgh).congr hΦ.2.2 hΨ.2.2 ψ₂ fun a b e => (w₂ a).trans e)⟩,
    w', hw', boundaryRelated_of_isDisjointUnion hl
      (boundaryRelated_of_isDisjointUnion hfg
        (bf.congr hΦ.1 hΨ.1 e₁ fun a b e => e ▸ w₁' a)
        ((bg.comp bgh).congr hΦ.2.1 hΨ.2.1 e₂ fun a b e => e ▸ (w₂' _).trans (u₁' a)))
      ((bh.comp bgh).congr hΦ.2.2 hΨ.2.2 ψ₂ fun a b e => e ▸ (w₂' _).trans (u₂' a))⟩,
    e₁, e₂, ψ₂⟩

end Summands

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The collars of a tensor product of 1-cells contain those of the factors. -/
theorem collars_tensorHom {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b')
    {ε δ : ℝ} (h : δ ≤ ε) :
    let F := (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bordism
    (∀ p, B.cells.sumInl f g p ∉ F.inCollar '' {q | q.1.1 0 < ε} →
        p ∉ (B.hom f).bordism.inCollar '' {q | q.1.1 0 < δ}) ∧
      (∀ p, B.cells.sumInl f g p ∉ F.outCollar '' {q | q.1.1 0 < ε} →
        p ∉ (B.hom f).bordism.outCollar '' {q | q.1.1 0 < δ}) ∧
      (∀ p, B.cells.sumInr f g p ∉ F.inCollar '' {q | q.1.1 0 < ε} →
        p ∉ (B.hom g).bordism.inCollar '' {q | q.1.1 0 < δ}) ∧
      ∀ p, B.cells.sumInr f g p ∉ F.outCollar '' {q | q.1.1 0 < ε} →
        p ∉ (B.hom g).bordism.outCollar '' {q | q.1.1 0 < δ} := by
  obtain ⟨-, ι₁, ι₂, -, -, h₁, h₂⟩ := B.obj_tensor a b
  obtain ⟨-, κ₁, κ₂, -, -, h₁', h₂'⟩ := B.obj_tensor a' b'
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨i₁, i₂⟩, o₁, o₂⟩ := B.isTensorUnion.1 f g
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro p hp ⟨⟨t, x⟩, ht, rfl⟩
  · exact hp ⟨(t, ι₁ x), ht.trans_le h, i₁ t x _ (h₁ _ x)⟩
  · exact hp ⟨(t, κ₁ x), ht.trans_le h, o₁ t x _ (h₁' _ x)⟩
  · exact hp ⟨(t, ι₂ x), ht.trans_le h, i₂ t x _ (h₂ _ x)⟩
  · exact hp ⟨(t, κ₂ x), ht.trans_le h, o₂ t x _ (h₂' _ x)⟩

/-- The collars of a tensor product over the ends of its factors, and such ends. -/
theorem tensor_ends {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    let M := B.toSymMonBicat.monoidal
    let h := (B.hom (M.tensorHom f g)).bordism
    ((∀ t x z, (B.obj (M.tensorObj a b)).bounding.outEnd z =
          B.boundSumInl a b ((B.obj a).bounding.outEnd x) →
        h.inCollar (t, z) = B.cells.sumInl f g ((B.hom f).bordism.inCollar (t, x))) ∧
      ∀ t x z, (B.obj (M.tensorObj a b)).bounding.outEnd z =
          B.boundSumInr a b ((B.obj b).bounding.outEnd x) →
        h.inCollar (t, z) = B.cells.sumInr f g ((B.hom g).bordism.inCollar (t, x))) ∧
    ((∀ t x z, (B.obj (M.tensorObj a' b')).bounding.outEnd z =
          B.boundSumInl a' b' ((B.obj a').bounding.outEnd x) →
        h.outCollar (t, z) = B.cells.sumInl f g ((B.hom f).bordism.outCollar (t, x))) ∧
      ∀ t x z, (B.obj (M.tensorObj a' b')).bounding.outEnd z =
          B.boundSumInr a' b' ((B.obj b').bounding.outEnd x) →
        h.outCollar (t, z) = B.cells.sumInr f g ((B.hom g).bordism.outCollar (t, x))) :=
  ⟨(B.isTensorUnion.1 f g).2.2.2.2.2.2.2.2.2.1, (B.isTensorUnion.1 f g).2.2.2.2.2.2.2.2.2.2⟩

/-- Every end point of a tensor product comes from a factor, and those of a factor are end
points. -/
theorem tensor_outEnd (a b : B.toSymMonBicat.carrier) :
    let C := B.obj (B.toSymMonBicat.monoidal.tensorObj a b)
    (∀ z, (∃ x, C.bounding.outEnd z = B.boundSumInl a b ((B.obj a).bounding.outEnd x)) ∨
      ∃ x, C.bounding.outEnd z = B.boundSumInr a b ((B.obj b).bounding.outEnd x)) ∧
    (∀ x, ∃ z, C.bounding.outEnd z = B.boundSumInl a b ((B.obj a).bounding.outEnd x)) ∧
      ∀ x, ∃ z, C.bounding.outEnd z = B.boundSumInr a b ((B.obj b).bounding.outEnd x) := by
  obtain ⟨-, ι₁, ι₂, hι₁, hι₂, h₁, h₂⟩ := B.obj_tensor a b
  have key : ∀ {M N C : ClosedOrientedManifold 1}, C = M.sum N →
      ∀ {i : M.carrier → C.carrier} {j : N.carrier → C.carrier},
        HEq i (Sum.inl : M.carrier → M.carrier ⊕ N.carrier) →
        HEq j (Sum.inr : N.carrier → M.carrier ⊕ N.carrier) →
        ∀ z, (∃ x, i x = z) ∨ ∃ x, j x = z := by
    rintro M N C rfl i j hi hj
    obtain rfl := eq_of_heq hi
    obtain rfl := eq_of_heq hj
    exact fun z => z.rec (fun x => Or.inl ⟨x, rfl⟩) fun x => Or.inr ⟨x, rfl⟩
  exact ⟨fun z => (key (B.cells.obj_monoidal.1 a b) hι₁ hι₂ z).imp
    (fun ⟨x, hx⟩ => ⟨x, hx ▸ h₁ _ x⟩) fun ⟨x, hx⟩ => ⟨x, hx ▸ h₂ _ x⟩,
    fun x => ⟨ι₁ x, h₁ _ x⟩, fun x => ⟨ι₂ x, h₂ _ x⟩⟩

/-- A map which matches the three summands of a threefold tensor product is surjective. -/
theorem surjective_of_isSummandMatch {a b c : B.toSymMonBicat.carrier} {X : Type} {i₁ i₂ i₃}
    {Φ : X → (B.obj (B.toSymMonBicat.monoidal.tensorObj a
      (B.toSymMonBicat.monoidal.tensorObj b c))).bounding.carrier}
    (h : IsSummandMatch i₁ i₂ i₃ (B.boundSumInl a _) (B.boundSumInr a _ ∘ B.boundSumInl b c)
      (B.boundSumInr a _ ∘ B.boundSumInr b c) Φ) : Surjective Φ := fun z => by
  rcases (B.obj_tensor a _).1.2.1.sup_eq_top.ge (mem_univ z) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, h.1 p⟩
  · rcases (B.obj_tensor b c).1.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨_, h.2.1 q⟩, ⟨_, h.2.2 q⟩]

/-- A map which swaps the two summands of a tensor product is surjective. -/
theorem surjective_of_isSummandSwap {a b : B.toSymMonBicat.carrier} {X : Type} {i₁ i₂}
    {Φ : X → (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier}
    (h : IsSummandSwap i₁ i₂ (B.boundSumInl a b) (B.boundSumInr a b) Φ) : Surjective Φ :=
  fun z => by
  rcases (B.obj_tensor a b).1.2.1.sup_eq_top.ge (mem_univ z) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, h.2 p⟩, ⟨_, h.1 p⟩]

/-- **The naturality cells of the associator are good**, with their inverses. -/
theorem isGoodCell_assocNat {a a' b b' c c' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    IsGoodCell (B.toSymMonBicat.monoidal.assocNat f g h).hom ∧
      IsGoodCell (B.toSymMonBicat.monoidal.assocNat f g h).inv := by
  let M := B.toSymMonBicat.monoidal
  obtain ⟨⟨ΦQ, hΦQ, hQ⟩, -⟩ := B.productCells.1 a b c
  obtain ⟨⟨ΦP, hΦP, hP⟩, -⟩ := B.productCells.1 a' b' c'
  obtain ⟨k₀, hk, k₁, k₂, k₃⟩ := exists_isFillable_regroup (B.isTensorUnion.1 f g)
    (B.isTensorUnion.1 (M.tensorHom f g) h) (B.isTensorUnion.1 g h)
    (B.isTensorUnion.1 f (M.tensorHom g h)) hΦQ hΦP
  dsimp only at k₁ k₂ k₃
  obtain ⟨Θ, ⟨ε₁, hε₁, m₁⟩, ⟨ε₂, hε₂, m₂⟩, ε₃, hε₃, m₃⟩ := B.cells.assocNat f g h
  obtain ⟨lI, lO⟩ := tensor_ends (M.tensorHom f g) h
  obtain ⟨fgI, fgO⟩ := tensor_ends f g
  obtain ⟨rI, rO⟩ := tensor_ends f (M.tensorHom g h)
  obtain ⟨ghI, ghO⟩ := tensor_ends g h
  refine isGoodCell_square (M.assocNat f g h) hP (surjective_of_isSummandMatch hΦP) hQ
    (surjective_of_isSummandMatch hΦQ) hk
    (fun q => ?_) (fun t z z' hz => ?_) (fun t z z' hz => ?_) Θ
    (ε := max ε₁ (max ε₂ ε₃)) (lt_max_of_lt_left hε₁) fun p hi ho => ?_
  · rcases (B.isTensorUnion.1 f (M.tensorHom g h)).2.1.2.1.sup_eq_top.ge (mem_univ q) with
      ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨_, k₁ p⟩
    · rcases (B.isTensorUnion.1 g h).2.1.2.1.sup_eq_top.ge (mem_univ p) with
        ⟨r, rfl⟩ | ⟨r, rfl⟩
      exacts [⟨_, k₂ r⟩, ⟨_, k₃ r⟩]
  · rcases (tensor_outEnd _ c).1 z with ⟨y, hy⟩ | ⟨w, hw⟩
    · rcases (tensor_outEnd a b).1 y with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [lI.1 t y z hy, fgI.1 t w y hw, k₁]
        refine (rI.1 t w z' (hz.symm.trans ?_)).symm
        rw [hy, hw]
        exact hΦQ.1 _
      · obtain ⟨y', hy'⟩ := (tensor_outEnd b c).2.1 w
        rw [lI.1 t y z hy, fgI.2 t w y hw, k₂, ← ghI.1 t w y' hy']
        refine (rI.2 t y' z' (hz.symm.trans ?_)).symm
        rw [hy, hw, hy']
        exact hΦQ.2.1 _
    · obtain ⟨y', hy'⟩ := (tensor_outEnd b c).2.2 w
      rw [lI.2 t w z hw, k₃, ← ghI.2 t w y' hy']
      refine (rI.2 t y' z' (hz.symm.trans ?_)).symm
      rw [hw, hy']
      exact hΦQ.2.2 _
  · rcases (tensor_outEnd _ c').1 z with ⟨y, hy⟩ | ⟨w, hw⟩
    · rcases (tensor_outEnd a' b').1 y with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [lO.1 t y z hy, fgO.1 t w y hw, k₁]
        refine (rO.1 t w z' (hz.symm.trans ?_)).symm
        rw [hy, hw]
        exact hΦP.1 _
      · obtain ⟨y', hy'⟩ := (tensor_outEnd b' c').2.1 w
        rw [lO.1 t y z hy, fgO.2 t w y hw, k₂, ← ghO.1 t w y' hy']
        refine (rO.2 t y' z' (hz.symm.trans ?_)).symm
        rw [hy, hw, hy']
        exact hΦP.2.1 _
    · obtain ⟨y', hy'⟩ := (tensor_outEnd b' c').2.2 w
      rw [lO.2 t w z hw, k₃, ← ghO.2 t w y' hy']
      refine (rO.2 t y' z' (hz.symm.trans ?_)).symm
      rw [hw, hy']
      exact hΦP.2.2 _
  · obtain ⟨-, ⟨-, hS, -⟩, -⟩ := B.isTensorUnion.1 (M.tensorHom f g) h
    obtain ⟨-, ⟨-, hS', -⟩, -⟩ := B.isTensorUnion.1 f g
    obtain ⟨cI, cO, -⟩ :=
      collars_tensorHom (M.tensorHom f g) h (le_refl (max ε₁ (max ε₂ ε₃)))
    rcases hS.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rcases hS'.sup_eq_top.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨dI, dO, -⟩ := collars_tensorHom f g (le_max_left ε₁ (max ε₂ ε₃))
        rw [k₁]
        exact m₁ w (dI _ (cI _ hi)) (dO _ (cO _ ho))
      · obtain ⟨-, -, dI, dO⟩ :=
          collars_tensorHom f g ((le_max_left ε₂ ε₃).trans (le_max_right ε₁ _))
        rw [k₂]
        exact m₂ w (dI _ (cI _ hi)) (dO _ (cO _ ho))
    · obtain ⟨-, -, dI, dO⟩ := collars_tensorHom (M.tensorHom f g) h
        ((le_max_right ε₂ ε₃).trans (le_max_right ε₁ _))
      rw [k₃]
      exact m₃ q (dI _ hi) (dO _ ho)

/-- **The naturality cells of the braiding are good**, with their inverses. -/
theorem isGoodCell_braidingNat {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    IsGoodCell (B.toSymMonBicat.symmetric.braiding.bNat f g).hom ∧
      IsGoodCell (B.toSymMonBicat.symmetric.braiding.bNat f g).inv := by
  obtain ⟨⟨ΦQ, hΦQ, hQ⟩, -⟩ := B.productCells.2.2.2 a b
  obtain ⟨⟨ΦP, hΦP, hP⟩, -⟩ := B.productCells.2.2.2 a' b'
  obtain ⟨k₀, hk, k₁, k₂⟩ := exists_isFillable_swap (B.isTensorUnion.1 f g)
    (B.isTensorUnion.1 g f) hΦQ hΦP
  obtain ⟨Θ, ⟨ε₁, hε₁, m₁⟩, ε₂, hε₂, m₂⟩ := B.cells.braidingNat f g
  obtain ⟨lI, lO⟩ := tensor_ends f g
  obtain ⟨rI, rO⟩ := tensor_ends g f
  refine isGoodCell_square (B.toSymMonBicat.symmetric.braiding.bNat f g) hP
    (surjective_of_isSummandSwap hΦP) hQ (surjective_of_isSummandSwap hΦQ) hk
    (fun q => ?_) (fun t z z' hz => ?_) (fun t z z' hz => ?_) Θ
    (ε := max ε₁ ε₂) (lt_max_of_lt_left hε₁) fun p hi ho => ?_
  · rcases (B.isTensorUnion.1 g f).2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [⟨_, k₂ p⟩, ⟨_, k₁ p⟩]
  · rcases (tensor_outEnd a b).1 z with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [lI.1 t w z hw, k₁]
      exact (rI.2 t w z' (hz.symm.trans ((congrArg ΦQ hw).trans (hΦQ.1 _)))).symm
    · rw [lI.2 t w z hw, k₂]
      exact (rI.1 t w z' (hz.symm.trans ((congrArg ΦQ hw).trans (hΦQ.2 _)))).symm
  · rcases (tensor_outEnd a' b').1 z with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [lO.1 t w z hw, k₁]
      exact (rO.2 t w z' (hz.symm.trans ((congrArg ΦP hw).trans (hΦP.1 _)))).symm
    · rw [lO.2 t w z hw, k₂]
      exact (rO.1 t w z' (hz.symm.trans ((congrArg ΦP hw).trans (hΦP.2 _)))).symm
  · obtain ⟨-, ⟨-, hS, -⟩, -⟩ := B.isTensorUnion.1 f g
    rcases hS.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨dI, dO, -⟩ := collars_tensorHom f g (le_max_left ε₁ ε₂)
      rw [k₁]
      exact m₁ q (dI _ hi) (dO _ ho)
    · obtain ⟨-, -, dI, dO⟩ := collars_tensorHom f g (le_max_right ε₁ ε₂)
      rw [k₂]
      exact m₂ q (dI _ hi) (dO _ ho)

end BordismPresentation.Signature

end
