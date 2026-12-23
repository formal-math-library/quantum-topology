import Canon.Lemmas.FactorizationHomology.ComponentsPushout
import Canon.Lemmas.FactorizationHomology.DiscLikeUnion
import Canon.Lemmas.FactorizationHomology.FinsuppColimit

/-!
# Finitely supported functions on connected components, and collar-gluings

For a commutative monoid `A`, the functor that sends a manifold `M` to the set of finitely
supported functions from the connected components of `M` to `A` turns, for a collar-gluing
`f : M → [-1, 1]`, the diagram of the open submanifolds `f ⁻¹' U`, for `U` a disc-like open
subset of `[-1, 1]`, into a diagram of sets whose colimit is its value on `M`.  This colimit is
the relative tensor product of the commutative monoids of the two pieces over that of the
collar, a quotient of their product, and not the pushout of the sets.

The statement takes as hypotheses what the collar gives: the preimages of the disc-like sets
are finitary manifolds, and the inclusions between the preimages of two intervals of the same
kind are bijections on connected components; and two facts on the disc-like sets, that they lie
in `[-1, 1]` and that none of them is `[-1, 1]`.

## Main results

* `FactorizationHomology.nonempty_isColimit_finsupp_components_preimageCocone`: the colimit.
-/

open CategoryTheory Limits Set

namespace FactorizationHomology

open IsExcisive

variable {n : ℕ} {M : Mfld.{0} n} (f : C(M, ℝ))

/-- The connected component of a point in the preimage of a set of real numbers. -/
def preimageComponent (U : Set ℝ) (x : M) (hx : f x ∈ U) : ConnectedComponents (f ⁻¹' U) :=
  ConnectedComponents.mk ⟨x, hx⟩

variable {f}

/-- Every connected component of a preimage is the component of a point. -/
theorem exists_eq_preimageComponent {U : Set ℝ} (z : ConnectedComponents (f ⁻¹' U)) :
    ∃ (x : M) (hx : f x ∈ U), z = preimageComponent f U x hx := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe z
  exact ⟨x, hx, rfl⟩

/-- Two points with the same component in the preimage of a set have the same component in
the preimage of a larger set. -/
theorem preimageComponent_eq_of_subset {U W : Set ℝ} (hUW : U ⊆ W) {x x' : M} {hx : f x ∈ U}
    {hx' : f x' ∈ U} (h : preimageComponent f U x hx = preimageComponent f U x' hx') :
    preimageComponent f W x (hUW hx) = preimageComponent f W x' (hUW hx') :=
  congrArg (continuous_inclusion (preimage_mono hUW)).connectedComponentsMap h

/-- Two points with the same component in a preimage have the same component in the
manifold. -/
theorem connectedComponents_mk_eq_of_preimageComponent_eq {U : Set ℝ} {x x' : M}
    {hx : f x ∈ U} {hx' : f x' ∈ U}
    (h : preimageComponent f U x hx = preimageComponent f U x' hx') :
    (ConnectedComponents.mk x : ConnectedComponents M) = ConnectedComponents.mk x' :=
  congrArg (continuous_subtype_val : Continuous (Subtype.val : f ⁻¹' U → M)).connectedComponentsMap
    h

/-- A surjection on connected components between the preimages of two sets moves every point
of the larger preimage, inside its component, into the smaller one. -/
theorem exists_preimageComponent_eq {U W : Set ℝ} (h : f ⁻¹' U ⊆ f ⁻¹' W)
    (hs : Function.Surjective (continuous_inclusion h).connectedComponentsMap) (x : M)
    (hx : f x ∈ W) :
    ∃ (x' : M) (hx' : f x' ∈ U), preimageComponent f W x' (h hx') = preimageComponent f W x hx := by
  obtain ⟨z, hz⟩ := hs (preimageComponent f W x hx)
  obtain ⟨x', hx', rfl⟩ := exists_eq_preimageComponent z
  exact ⟨x', hx', hz⟩

/-- For a commutative monoid `A` and a map `f` from a manifold `M` to `[-1, 1]` such that the
preimages of the disc-like sets are finitary manifolds and the inclusions between the preimages
of two intervals of the same kind are bijections on connected components, the sets of finitely
supported functions from the connected components of the preimages `f ⁻¹' U` to `A`, for `U`
disc-like, have the set of finitely supported functions from the connected components of `M`
to `A` as their colimit.  Two facts on the sets of the index category are hypotheses as well:
they lie in `[-1, 1]`, and none of them is all of `[-1, 1]`.  Every element is carried to the preimage of `[-1, 0) ∪ (0, 1]`, and
two elements there with the same image are joined through the preimages of
`[-1, -1/2) ∪ (-1/2, 0) ∪ (0, 1]`, `[-1, -1/2) ∪ (-1/2, 1]` and `[-1, -1/2) ∪ (0, 1]`: the
truncated bar construction. -/
theorem nonempty_isColimit_finsupp_components_preimageCocone (A : Type) [AddCommMonoid A]
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    (hfin : ∀ {U : Set ℝ}, IsDiscLike U → IsFinitaryManifold n (f ⁻¹' U))
    (hsub : ∀ X : DiscLikeIndex n f, X.down.1 ⊆ Icc (-1 : ℝ) 1)
    (hIcc : ∀ X : DiscLikeIndex n f, X.down.1 ≠ Icc (-1 : ℝ) 1)
    (hIco : ∀ {a b : ℝ}, -1 < a → a ≤ b → b ≤ 1 →
      ∀ h : f ⁻¹' Ico (-1) a ⊆ f ⁻¹' Ico (-1) b,
        Function.Bijective (continuous_inclusion h).connectedComponentsMap)
    (hIoc : ∀ {a b : ℝ}, -1 ≤ a → a ≤ b → b < 1 →
      ∀ h : f ⁻¹' Ioc b 1 ⊆ f ⁻¹' Ioc a 1,
        Function.Bijective (continuous_inclusion h).connectedComponentsMap)
    (hIoo : ∀ {a a' b' b : ℝ}, -1 ≤ a → a ≤ a' → a' < b' → b' ≤ b → b ≤ 1 →
      ∀ h : f ⁻¹' Ioo a' b' ⊆ f ⁻¹' Ioo a b,
        Function.Bijective (continuous_inclusion h).connectedComponentsMap) :
    Nonempty (IsColimit ((finsuppFunctor A).mapCocone
      ((Mfld.components n).mapCocone (preimageCocone n f)))) := by
  let obj : ∀ U : Set ℝ, IsDiscLike U → DiscLikeIndex n f := fun U hU => ⟨⟨U, hU, hfin hU⟩⟩
  let T : DiscLikeIndex n f ⥤ Type := preimageFunctor n f ⋙ Mfld.components n
  have hrepr : ∀ (X : DiscLikeIndex n f) (z : T.obj X),
      ∃ (x : M) (hx : f x ∈ X.down.1), z = preimageComponent f X.down.1 x hx :=
    fun X z => exists_eq_preimageComponent z
  -- the basic intervals and the four sets of the span
  have hI0 : IsCollarInterval (Ico (-1 : ℝ) 0) := Or.inl ⟨0, by norm_num, by norm_num, rfl⟩
  have hI1 : IsCollarInterval (Ioc (0 : ℝ) 1) :=
    Or.inr (Or.inr ⟨0, by norm_num, by norm_num, rfl⟩)
  have hI3 : IsCollarInterval (Ioc (-1 / 2 : ℝ) 1) :=
    Or.inr (Or.inr ⟨-1 / 2, by norm_num, by norm_num, rfl⟩)
  have hI4 : IsCollarInterval (Ioo (-1 / 2 : ℝ) 0) :=
    Or.inr (Or.inl ⟨-1 / 2, 0, by norm_num, by norm_num, by norm_num, rfl⟩)
  let u₀ : DiscLikeIndex n f := obj (Ico (-1 : ℝ) 0 ∪ Ioc 0 1)
    (isDiscLike_Ico_union_Ioc_of_le (by norm_num) le_rfl (by norm_num))
  let u₁ : DiscLikeIndex n f := obj (Ico (-1 : ℝ) (-1 / 2) ∪ Ioc (-1 / 2) 1)
    (isDiscLike_Ico_union_Ioc_of_le (by norm_num) le_rfl (by norm_num))
  let v₂ : DiscLikeIndex n f := obj (Ico (-1 : ℝ) (-1 / 2) ∪ Ioc 0 1)
    (isDiscLike_Ico_union_Ioc_of_le (by norm_num) (by norm_num) (by norm_num))
  let v₁ : DiscLikeIndex n f := obj (Ico (-1 : ℝ) (-1 / 2) ∪ Ioc 0 1 ∪ Ioo (-1 / 2) 0)
    ((isDiscLike_Ico_union_Ioc_of_le (by norm_num) (by norm_num) (by norm_num)).union_of_disjoint
      (isDiscLike_of_isCollarInterval hI4) (disjoint_left.2 fun x hx hx' => by
        rcases hx with hx | hx
        · linarith [hx.2, hx'.1]
        · linarith [hx.1, hx'.2]))
  let p : v₁ ⟶ u₀ := ⟨⟨by
    rintro x ((hx | hx) | hx)
    · exact Or.inl ⟨hx.1, by linarith [hx.2]⟩
    · exact Or.inr hx
    · exact Or.inl ⟨by linarith [hx.1], hx.2⟩⟩⟩
  let q : v₁ ⟶ u₁ := ⟨⟨by
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨by linarith [hx.1], hx.2⟩
    · exact Or.inr ⟨hx.1, by linarith [hx.2]⟩⟩⟩
  let g : v₂ ⟶ u₁ := ⟨⟨by
    rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨by linarith [hx.1], hx.2⟩⟩⟩
  let g₀ : v₂ ⟶ u₀ := ⟨⟨by
    rintro x (hx | hx)
    · exact Or.inl ⟨hx.1, by linarith [hx.2]⟩
    · exact Or.inr hx⟩⟩
  have hpre2 : f ⁻¹' Ico (-1 : ℝ) (-1 / 2) ⊆ f ⁻¹' Ico (-1 : ℝ) 0 :=
    preimage_mono (Ico_subset_Ico_right (by norm_num))
  have hpre3 : f ⁻¹' Ioc (0 : ℝ) 1 ⊆ f ⁻¹' Ioc (-1 / 2 : ℝ) 1 :=
    preimage_mono (Ioc_subset_Ioc_left (by norm_num))
  refine nonempty_isColimit_mapCocone_finsuppFunctor A T
    ((Mfld.components n).mapCocone (preimageCocone n f)) u₀ ?_ p q g g₀ ?_ ?_ ?_
  · -- every disc-like set lies in one that is covered, up to components, from one in `u₀`
    intro X
    have hsub : X.down.1 ⊆ Icc (-1 : ℝ) 1 := hsub X
    by_cases h0 : (0 : ℝ) ∈ X.down.1
    · obtain ⟨t, ht, htU⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, t ∉ X.down.1 := by
        by_contra hall
        exact hIcc X (Subset.antisymm hsub
          fun t ht => by_contra fun htU => hall ⟨t, ht, htU⟩)
      have ht0 : t ≠ 0 := fun h => htU (h ▸ h0)
      have hne : ∀ x ∈ X.down.1, x ≠ t := fun x hx h => htU (h ▸ hx)
      rcases eq_or_lt_of_le ht.1 with h1 | h1
      · -- the set misses `-1`
        have hpre : f ⁻¹' Ioc (0 : ℝ) 1 ⊆ f ⁻¹' Ioc (-1 : ℝ) 1 :=
          preimage_mono (Ioc_subset_Ioc_left (by norm_num))
        refine ⟨obj (Ioc (-1 : ℝ) 1) (isDiscLike_Ioc_of_lt le_rfl (by norm_num)),
          obj (Ioc (0 : ℝ) 1) (isDiscLike_of_isCollarInterval hI1),
          ⟨⟨fun x hx => ⟨lt_of_le_of_ne (hsub hx).1 fun h => hne x hx (h.symm.trans h1),
            (hsub hx).2⟩⟩⟩, ⟨⟨Ioc_subset_Ioc_left (by norm_num)⟩⟩, ⟨⟨subset_union_right⟩⟩,
          fun z => ?_⟩
        obtain ⟨x, hx, rfl⟩ := hrepr _ z
        obtain ⟨x', hx', he⟩ := exists_preimageComponent_eq hpre
          (hIoc le_rfl (by norm_num) (by norm_num) hpre).surjective x hx
        exact ⟨preimageComponent f _ x' hx', he⟩
      · rcases eq_or_lt_of_le ht.2 with h2 | h2
        · -- the set misses `1`
          have hpre : f ⁻¹' Ico (-1 : ℝ) 0 ⊆ f ⁻¹' Ico (-1 : ℝ) 1 :=
            preimage_mono (Ico_subset_Ico_right (by norm_num))
          refine ⟨obj (Ico (-1 : ℝ) 1) (isDiscLike_Ico_of_lt (by norm_num) le_rfl),
            obj (Ico (-1 : ℝ) 0) (isDiscLike_of_isCollarInterval hI0),
            ⟨⟨fun x hx => ⟨(hsub hx).1,
              lt_of_le_of_ne (hsub hx).2 fun h => hne x hx (h.trans h2.symm)⟩⟩⟩,
            ⟨⟨Ico_subset_Ico_right (by norm_num)⟩⟩, ⟨⟨subset_union_left⟩⟩, fun z => ?_⟩
          obtain ⟨x, hx, rfl⟩ := hrepr _ z
          obtain ⟨x', hx', he⟩ := exists_preimageComponent_eq hpre
            (hIco (by norm_num) (by norm_num) le_rfl hpre).surjective x hx
          exact ⟨preimageComponent f _ x' hx', he⟩
        · -- the set misses a point `t` of the open interval, and `t ≠ 0`
          have hJ1 : IsCollarInterval (Ico (-1 : ℝ) t) := Or.inl ⟨t, h1, h2.le, rfl⟩
          have hJ2 : IsCollarInterval (Ioc t (1 : ℝ)) := Or.inr (Or.inr ⟨t, h1.le, h2, rfl⟩)
          let X' : DiscLikeIndex n f := obj (Ico (-1 : ℝ) t ∪ Ioc t 1)
            (isDiscLike_Ico_union_Ioc_of_le h1 le_rfl h2)
          have hXX' : X.down.1 ⊆ Ico (-1 : ℝ) t ∪ Ioc t 1 := fun x hx =>
            (lt_or_gt_of_ne (hne x hx)).elim (fun h => Or.inl ⟨(hsub hx).1, h⟩)
              fun h => Or.inr ⟨h, (hsub hx).2⟩
          rcases lt_or_gt_of_ne ht0 with h3 | h3
          · have hpre : f ⁻¹' Ioc (0 : ℝ) 1 ⊆ f ⁻¹' Ioc t 1 :=
              preimage_mono (Ioc_subset_Ioc_left h3.le)
            refine ⟨X', obj (Ico (-1 : ℝ) t ∪ Ioc 0 1)
              (isDiscLike_Ico_union_Ioc_of_le h1 h3.le (by norm_num)), ⟨⟨hXX'⟩⟩,
              ⟨⟨union_subset_union_right _ (Ioc_subset_Ioc_left h3.le)⟩⟩,
              ⟨⟨union_subset_union_left _ (Ico_subset_Ico_right h3.le)⟩⟩, fun z => ?_⟩
            obtain ⟨x, hx, rfl⟩ := hrepr _ z
            rcases hx with hx | hx
            · exact ⟨preimageComponent f _ x (Or.inl hx), rfl⟩
            · obtain ⟨x', hx', he⟩ := exists_preimageComponent_eq hpre
                (hIoc h1.le h3.le (by norm_num) hpre).surjective x hx
              exact ⟨preimageComponent f _ x' (Or.inr hx'), preimageComponent_eq_of_subset
                (subset_union_right : Ioc t (1 : ℝ) ⊆ Ico (-1 : ℝ) t ∪ Ioc t 1) he⟩
          · have hpre : f ⁻¹' Ico (-1 : ℝ) 0 ⊆ f ⁻¹' Ico (-1 : ℝ) t :=
              preimage_mono (Ico_subset_Ico_right h3.le)
            refine ⟨X', obj (Ico (-1 : ℝ) 0 ∪ Ioc t 1)
              (isDiscLike_Ico_union_Ioc_of_le (by norm_num) h3.le h2), ⟨⟨hXX'⟩⟩,
              ⟨⟨union_subset_union_left _ (Ico_subset_Ico_right h3.le)⟩⟩,
              ⟨⟨union_subset_union_right _ (Ioc_subset_Ioc_left h3.le)⟩⟩, fun z => ?_⟩
            obtain ⟨x, hx, rfl⟩ := hrepr _ z
            rcases hx with hx | hx
            · obtain ⟨x', hx', he⟩ := exists_preimageComponent_eq hpre
                (hIco (by norm_num) h3.le h2.le hpre).surjective x hx
              exact ⟨preimageComponent f _ x' (Or.inl hx'), preimageComponent_eq_of_subset
                (subset_union_left : Ico (-1 : ℝ) t ⊆ Ico (-1 : ℝ) t ∪ Ioc t 1) he⟩
            · exact ⟨preimageComponent f _ x (Or.inr hx), rfl⟩
    · refine ⟨u₀, u₀, ⟨⟨fun x hx => ?_⟩⟩, 𝟙 u₀, 𝟙 u₀,
        fun z => ⟨z, Functor.map_id_apply T u₀ z⟩⟩
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      exact (lt_or_gt_of_ne hx0).elim (fun h => Or.inl ⟨(hsub hx).1, h⟩)
        fun h => Or.inr ⟨h, (hsub hx).2⟩
  · -- every component over `u₀` is carried along the span unchanged
    intro z
    obtain ⟨x, hx, rfl⟩ := hrepr u₀ z
    rcases hx with hx | hx
    · obtain ⟨x', hx', he⟩ := exists_preimageComponent_eq hpre2
        (hIco (by norm_num) (by norm_num) (by norm_num) hpre2).surjective x hx
      have key := preimageComponent_eq_of_subset
        (subset_union_left : Ico (-1 : ℝ) 0 ⊆ Ico (-1 : ℝ) 0 ∪ Ioc 0 1) he
      exact ⟨preimageComponent f _ x' (Or.inl (Or.inl hx')),
        preimageComponent f _ x' (Or.inl hx'), key, rfl, key⟩
    · exact ⟨preimageComponent f _ x (Or.inl (Or.inr hx)),
        preimageComponent f _ x (Or.inr hx), rfl, rfl, rfl⟩
  · -- every component of `M` meets the preimage of `u₀`
    intro s
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact ⟨preimageComponent f _ x (Or.inl ⟨(hf x).1, h⟩), rfl⟩
    · have hpre : f ⁻¹' Ioo (-1 / 2 : ℝ) (-1 / 4) ⊆ f ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2) :=
        preimage_mono (Ioo_subset_Ioo_right (by norm_num))
      obtain ⟨x', hx', he⟩ := exists_preimageComponent_eq hpre
        (hIoo (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) hpre).surjective x
        ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩
      exact ⟨preimageComponent f _ x' (Or.inl ⟨(hf x').1, by linarith [hx'.2]⟩),
        connectedComponents_mk_eq_of_preimageComponent_eq he⟩
    · exact ⟨preimageComponent f _ x (Or.inr ⟨h, (hf x).2⟩), rfl⟩
  · -- the fibres of the leg at `u₀` are generated by the span
    let R : T.obj u₀ → T.obj u₀ → Prop := fun a b => ∃ (x₁ : T.obj v₁) (x₂ : T.obj v₂),
      T.map p x₁ = a ∧ T.map q x₁ = T.map g x₂ ∧ T.map g₀ x₂ = b
    have hA : IsOpen (f ⁻¹' Ico (-1 : ℝ) 0) := isOpen_preimage_of_isCollarInterval hf hI0
    have hB : IsOpen (f ⁻¹' Ioc (-1 / 2 : ℝ) 1) := isOpen_preimage_of_isCollarInterval hf hI3
    have hAB : f ⁻¹' Ico (-1 : ℝ) 0 ∪ f ⁻¹' Ioc (-1 / 2 : ℝ) 1 = univ :=
      eq_univ_of_forall fun x => (lt_or_ge (f x) 0).elim (fun h => Or.inl ⟨(hf x).1, h⟩)
        fun h => Or.inr ⟨by linarith, (hf x).2⟩
    let e : ConnectedComponents (f ⁻¹' Ioc (0 : ℝ) 1) ≃
        ConnectedComponents (f ⁻¹' Ioc (-1 / 2 : ℝ) 1) :=
      Equiv.ofBijective _ (hIoc (by norm_num) (by norm_num) (by norm_num) hpre3)
    let α : ConnectedComponents (f ⁻¹' Ico (-1 : ℝ) 0) → Quot R := fun s =>
      Quot.mk R ((continuous_inclusion (preimage_mono
        (subset_union_left : Ico (-1 : ℝ) 0 ⊆ Ico (-1 : ℝ) 0 ∪ Ioc 0 1))).connectedComponentsMap s)
    let β : ConnectedComponents (f ⁻¹' Ioc (-1 / 2 : ℝ) 1) → Quot R := fun s =>
      Quot.mk R ((continuous_inclusion (preimage_mono
        (subset_union_right : Ioc (0 : ℝ) 1 ⊆ Ico (-1 : ℝ) 0 ∪ Ioc 0 1))).connectedComponentsMap
          (e.symm s))
    have hsymm : ∀ (x : M) (hx : f x ∈ Ioc (0 : ℝ) 1),
        e.symm (preimageComponent f (Ioc (-1 / 2 : ℝ) 1) x (hpre3 hx)) =
          preimageComponent f (Ioc (0 : ℝ) 1) x hx :=
      fun x hx => e.symm_apply_eq.2 rfl
    have hab : ∀ (z : M) (hz : z ∈ f ⁻¹' Ico (-1 : ℝ) 0 ∩ f ⁻¹' Ioc (-1 / 2 : ℝ) 1),
        α (ConnectedComponents.mk ⟨z, hz.1⟩) = β (ConnectedComponents.mk ⟨z, hz.2⟩) := by
      intro z hz
      obtain ⟨x', hx', hex⟩ := exists_eq_preimageComponent
        (e.symm (preimageComponent f (Ioc (-1 / 2 : ℝ) 1) z hz.2))
      have he : preimageComponent f (Ioc (-1 / 2 : ℝ) 1) x' (hpre3 hx') =
          preimageComponent f (Ioc (-1 / 2 : ℝ) 1) z hz.2 :=
        (e.symm_apply_eq.1 hex).symm
      have hβ : β (ConnectedComponents.mk ⟨z, hz.2⟩) =
          Quot.mk R (preimageComponent f (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) x' (Or.inr hx')) :=
        congrArg (fun s => Quot.mk R ((continuous_inclusion (preimage_mono
          (subset_union_right : Ioc (0 : ℝ) 1 ⊆ Ico (-1 : ℝ) 0 ∪ Ioc 0 1))).connectedComponentsMap
            s)) hex
      rw [hβ]
      refine Quot.sound ⟨preimageComponent f _ z (Or.inr ⟨hz.2.1, hz.1.2⟩),
        preimageComponent f _ x' (Or.inr hx'), rfl, ?_, rfl⟩
      exact (preimageComponent_eq_of_subset
        (subset_union_right : Ioc (-1 / 2 : ℝ) 1 ⊆ Ico (-1 : ℝ) (-1 / 2) ∪ Ioc (-1 / 2) 1)
        he).symm
    obtain ⟨d, ⟨hdA, hdB⟩, -⟩ := existsUnique_connectedComponents_lift hA hB hAB
      (hfin (isDiscLike_of_isCollarInterval hI0)).exists_isOpen_isPreconnected
      (hfin (isDiscLike_of_isCollarInterval hI3)).exists_isOpen_isPreconnected α β hab
    have hd : ∀ z : T.obj u₀,
        d (((Mfld.components n).mapCocone (preimageCocone n f)).ι.app u₀ z) = Quot.mk R z := by
      intro z
      obtain ⟨x, hx, rfl⟩ := hrepr u₀ z
      rcases hx with hx | hx
      · exact hdA ⟨x, hx⟩
      · refine (hdB ⟨x, hpre3 hx⟩).trans ?_
        exact congrArg (fun s => Quot.mk R ((continuous_inclusion (preimage_mono
          (subset_union_right : Ioc (0 : ℝ) 1 ⊆ Ico (-1 : ℝ) 0 ∪ Ioc 0 1))).connectedComponentsMap
            s)) (hsymm x hx)
    intro x x' hxx'
    exact Quot.eqvGen_exact ((hd x).symm.trans ((congrArg d hxx').trans (hd x')))

end FactorizationHomology
