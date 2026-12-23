/-
Gluing decompositions split over the components of the manifold obtained.
-/
import Canon.BlobComplex.LocalRelations
import Canon.Lemmas.TopManifold.Basic

/-!
# Gluing decompositions and disjoint unions

A gluing decomposition of a disjoint union is a pair of gluing decompositions, one of each part,
and gluing fields along it is gluing along both.  So the ideal property of local relations holds
for a ball component of a manifold that is glued into a ball component of another.

## Main results

* `BlobComplex.GluingSequence.exists_split`: a decomposition of a disjoint union splits.
* `BlobComplex.SystemOfFields.LocalRelations.map_restrictionMem_le`: gluing carries a relation on
  a component into the relations on the component that receives it.
-/

open Set Topology

universe w

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- A clopen part of a manifold is a manifold. -/
def Manifold.clopen (X : Manifold k) (U : Set X) (hU : IsClopen U) : Manifold k where
  carrier := ↥U
  compactSpace := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  isTopologicalManifold := X.isTopologicalManifold.of_isOpen hU.isOpen

/-- A manifold is the disjoint union of a clopen part and the complementary one. -/
def Manifold.clopenSum (X : Manifold k) (U : Set X) (hU : IsClopen U) :
    (X.clopen U hU).sum (X.clopen Uᶜ hU.compl) ≃ₜ X := by
  classical
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.sumCompl U)
    (continuous_sumElim.2 ⟨continuous_subtype_val, continuous_subtype_val⟩)

/-- An open embedding of a manifold into another has a complementary manifold. -/
theorem Manifold.exists_complement {X P : Manifold k} (ι : C(P, X)) (hι : IsOpenEmbedding ι) :
    ∃ (R : Manifold k) (e : P.sum R ≃ₜ X), ∀ p, e (Sum.inl p) = ι p := by
  have hU : IsClopen (range ι) := ⟨(isCompact_range ι.continuous).isClosed, hι.isOpen_range⟩
  exact ⟨X.clopen _ hU.compl,
    ((hι.isEmbedding.toHomeomorph : P ≃ₜ range ι).sumCongr (Homeomorph.refl _)).trans
      (X.clopenSum _ hU), fun p => rfl⟩

/-- A gluing restricts to a clopen part that contains both points of every identified pair. -/
theorem Gluing.exists_restrict {X W X' W' : Manifold (k + 1)} (g : Gluing X W) (i : C(X', X))
    (hi : IsOpenEmbedding i) (j : C(W', W)) (hj : Function.Injective j)
    (hij : range i = g.proj ⁻¹' range j) :
    ∃ g₁ : Gluing X' W', ∀ x, j (g₁.proj x) = g.proj (i x) := by
  have hUc : IsClopen (range i) := ⟨(isCompact_range i.continuous).isClosed, hi.isOpen_range⟩
  let V : Set g.seam := {p | (g.fst p).1 ∈ range i}
  have hV : IsClopen V := hUc.preimage (continuous_subtype_val.comp g.fst.continuous)
  have hsnd : ∀ p : g.seam, p ∈ V → (g.snd p).1 ∈ range i := fun p hp => by
    rw [hij, mem_preimage, ← (g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩)]
    exact (hij.subset hp :)
  let ei : X' ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let ej : W' ≃ₜ range j := (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
  have hei : ∀ u, i (ei.symm u) = u.1 := fun u =>
    congrArg Subtype.val (ei.apply_symm_apply u)
  have hej : ∀ u, j (ej.symm u) = u.1 := fun u =>
    congrArg Subtype.val (ej.apply_symm_apply u)
  have hbd : ∀ (u : range i), u.1 ∈ TopManifold.boundary (k + 1) X →
      ei.symm u ∈ TopManifold.boundary (k + 1) X' := fun u hu =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hi _).1 (by rwa [hei])
  let f₁ : C(g.seam.clopen V hV, X'.boundary) :=
    ⟨fun p => ⟨ei.symm ⟨(g.fst p.1).1, p.2⟩, hbd _ (g.fst p.1).2⟩,
      (ei.symm.continuous.comp ((continuous_subtype_val.comp
        (g.fst.continuous.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _⟩
  let f₂ : C(g.seam.clopen V hV, X'.boundary) :=
    ⟨fun p => ⟨ei.symm ⟨(g.snd p.1).1, hsnd p.1 p.2⟩, hbd _ (g.snd p.1).2⟩,
      (ei.symm.continuous.comp ((continuous_subtype_val.comp
        (g.snd.continuous.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _⟩
  have hf₁ : ∀ p, i (f₁ p).1 = (g.fst p.1).1 := fun p => hei _
  have hf₂ : ∀ p, i (f₂ p).1 = (g.snd p.1).1 := fun p => hei _
  let π : C(X', W') :=
    ⟨fun x => ej.symm ⟨g.proj (i x), (hij.subset (mem_range_self x) :)⟩,
      ej.symm.continuous.comp ((g.proj.continuous.comp i.continuous).subtype_mk _)⟩
  refine ⟨
    { seam := g.seam.clopen V hV
      fst := f₁
      snd := f₂
      fst_injective := fun p q h => Subtype.ext (g.fst_injective (Subtype.ext
        ((hf₁ p).symm.trans ((congrArg (fun v : X'.boundary => i v.1) h).trans (hf₁ q)))))
      snd_injective := fun p q h => Subtype.ext (g.snd_injective (Subtype.ext
        ((hf₂ p).symm.trans ((congrArg (fun v : X'.boundary => i v.1) h).trans (hf₂ q)))))
      disjoint_range := ?_
      proj := π
      proj_surjective := fun w => ?_
      proj_eq_iff := fun x y => ?_ }, fun x => hej _⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.1 g.disjoint_range ⟨p.1, rfl⟩ ⟨q.1, Subtype.ext
      ((hf₂ q).symm.trans ((congrArg (fun v : X'.boundary => i v.1) hq).trans (hf₁ p)))⟩
  · obtain ⟨x, hx⟩ := g.proj_surjective (j w)
    obtain ⟨x', rfl⟩ : x ∈ range i := hij.symm.subset ⟨w, hx.symm⟩
    exact ⟨x', hj ((hej _).trans hx)⟩
  · refine (hj.eq_iff.symm.trans ?_)
    show j (π x) = j (π y) ↔ _
    rw [show j (π x) = g.proj (i x) from hej _, show j (π y) = g.proj (i y) from hej _,
      g.proj_eq_iff, hi.injective.eq_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact ⟨⟨p, ⟨x, h₁⟩⟩, Or.inl ⟨hi.injective (h₁.trans (hf₁ ⟨p, ⟨x, h₁⟩⟩).symm),
          hi.injective (h₂.trans (hf₂ ⟨p, ⟨x, h₁⟩⟩).symm)⟩⟩
      · exact ⟨⟨p, ⟨y, h₂⟩⟩, Or.inr ⟨hi.injective (h₁.trans (hf₂ ⟨p, ⟨y, h₂⟩⟩).symm),
          hi.injective (h₂.trans (hf₁ ⟨p, ⟨y, h₂⟩⟩).symm)⟩⟩
    · rintro ⟨p, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact ⟨p.1, Or.inl ⟨(congrArg i h₁).trans (hf₁ p), (congrArg i h₂).trans (hf₂ p)⟩⟩
      · exact ⟨p.1, Or.inr ⟨(congrArg i h₁).trans (hf₂ p), (congrArg i h₂).trans (hf₁ p)⟩⟩

/-- A decomposition of a disjoint union is a decomposition of each part, and gluing fields along
it is gluing them along both. -/
theorem GluingSequence.exists_split : ∀ {k : ℕ} {X Z : Manifold k} (h : GluingSequence X Z)
    {Q R : Manifold k} (φ : Q.sum R ≃ₜ Z),
    ∃ (X₁ X₂ : Manifold k) (ψ : X₁.sum X₂ ≃ₜ X) (h₁ : GluingSequence X₁ Q)
      (h₂ : GluingSequence X₂ R),
      (∀ a, h.proj (ψ (Sum.inl a)) = φ (Sum.inl (h₁.proj a))) ∧
      (∀ b, h.proj (ψ (Sum.inr b)) = φ (Sum.inr (h₂.proj b))) ∧
      ∀ {n : ℕ} (S : SystemOfFields n) (a : S.Field X₁) (b : S.Field X₂),
        S.glueAlong h (S.map ψ (S.sumEquiv X₁ X₂ (a, b))) =
          (S.glueAlong h₁ a).bind fun q => (S.glueAlong h₂ b).map fun r =>
            S.map φ (S.sumEquiv Q R (q, r))
  | _, _, _, .homeo e, Q, R, φ =>
    ⟨Q, R, φ.trans e.symm, .homeo (Homeomorph.refl Q), .homeo (Homeomorph.refl R),
      fun a => e.apply_symm_apply _, fun b => e.apply_symm_apply _, fun S a b => by
        show some (S.map e (S.map (φ.trans e.symm) (S.sumEquiv Q R (a, b)))) =
          some (S.map φ (S.sumEquiv Q R (S.map (Homeomorph.refl Q) a, S.map (Homeomorph.refl R) b)))
        rw [← S.map_trans, S.map_refl, S.map_refl,
          show (φ.trans e.symm).trans e = φ from Homeomorph.ext fun x => e.apply_symm_apply _]⟩
  | _, X, _, .glue g h, Q, R, φ => by
    obtain ⟨Z₁, Z₂, χ, h₁, h₂, hp₁, hp₂, hS⟩ := exists_split h φ
    let jl : C(Z₁, _) := ⟨fun z => χ (Sum.inl z), χ.continuous.comp continuous_inl⟩
    let jr : C(Z₂, _) := ⟨fun z => χ (Sum.inr z), χ.continuous.comp continuous_inr⟩
    have hr₁ : IsClopen (range jl) := ⟨(isCompact_range jl.continuous).isClosed,
      (χ.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpen_range⟩
    have hU : IsClopen (g.proj ⁻¹' range jl) := hr₁.preimage g.proj.continuous
    have hcompl : (range jl)ᶜ = range jr := by
      ext z
      obtain ⟨u | u, rfl⟩ := χ.surjective z
      · exact iff_of_false (fun h => h ⟨u, rfl⟩)
          fun ⟨v, hv⟩ => Sum.inr_ne_inl (χ.injective hv)
      · exact iff_of_true (fun ⟨v, hv⟩ => Sum.inl_ne_inr (χ.injective hv)) ⟨u, rfl⟩
    set X₁ := X.clopen _ hU
    set X₂ := X.clopen _ hU.compl
    let ψ : X₁.sum X₂ ≃ₜ X := X.clopenSum _ hU
    obtain ⟨g₁, hg₁⟩ := g.exists_restrict (⟨Subtype.val, continuous_subtype_val⟩ : C(X₁, X))
      hU.isOpen.isOpenEmbedding_subtypeVal jl (χ.injective.comp Sum.inl_injective)
      Subtype.range_coe
    obtain ⟨g₂, hg₂⟩ := g.exists_restrict (⟨Subtype.val, continuous_subtype_val⟩ : C(X₂, X))
      hU.compl.isOpen.isOpenEmbedding_subtypeVal jr (χ.injective.comp Sum.inr_injective)
      (Subtype.range_coe.trans (by rw [← hcompl, preimage_compl]))
    let g' : Gluing (X₁.sum X₂) (Z₁.sum Z₂) :=
      { g.precomp ψ with
        proj := (⟨χ.symm, χ.symm.continuous⟩ : C(_, Z₁.sum Z₂)).comp (g.precomp ψ).proj
        proj_surjective := χ.symm.surjective.comp (g.precomp ψ).proj_surjective
        proj_eq_iff := fun x y => χ.symm.injective.eq_iff.trans ((g.precomp ψ).proj_eq_iff x y) }
    refine ⟨X₁, X₂, ψ, .glue g₁ h₁, .glue g₂ h₂, fun a => ?_, fun b => ?_, fun S a b => ?_⟩
    · exact (congrArg h.proj (hg₁ a).symm).trans (hp₁ _)
    · exact (congrArg h.proj (hg₂ b).symm).trans (hp₂ _)
    show (S.glue g (S.map ψ _)).bind (S.glueAlong h) = _
    rw [S.glue_map g' g ψ χ (fun p => (χ.apply_symm_apply _).symm),
      S.glue_sumEquiv g₁ g₂ g' (fun p => ?_) (fun p => ?_)]
    · show _ = ((S.glue g₁ a).bind (S.glueAlong h₁)).bind fun q =>
        ((S.glue g₂ b).bind (S.glueAlong h₂)).map _
      cases S.glue g₁ a with
      | none => rfl
      | some u =>
        cases S.glue g₂ b with
        | none =>
          show none = (S.glueAlong h₁ u).bind fun _ => none
          cases S.glueAlong h₁ u <;> rfl
        | some v => exact hS S u v
    · exact χ.injective ((χ.apply_symm_apply _).trans (hg₁ p).symm)
    · exact χ.injective ((χ.apply_symm_apply _).trans (hg₂ p).symm)

/-- A homeomorphism of disjoint unions that is the identity on the first part restricts to the
second parts. -/
theorem exists_homeomorph_inr {P A B : Manifold k} (Θ : P.sum A ≃ₜ P.sum B)
    (h : ∀ p, Θ (Sum.inl p) = Sum.inl p) :
    ∃ θ : A ≃ₜ B, ∀ a, Θ (Sum.inr a) = Sum.inr (θ a) := by
  have hA : ∀ a, ∃ b, Θ (Sum.inr a) = Sum.inr b := fun a => by
    rcases hb : Θ (Sum.inr a) with p | b
    · exact absurd (Θ.injective ((h p).trans hb.symm)) Sum.inl_ne_inr
    · exact ⟨b, rfl⟩
  choose θ hθ using hA
  have hcont : Continuous θ := by
    refine (IsOpenEmbedding.inr (X := P) (Y := B)).isEmbedding.continuous_iff.2 ?_
    rw [show (Sum.inr : B → P ⊕ B) ∘ θ = Θ ∘ Sum.inr from funext fun a => (hθ a).symm]
    exact Θ.continuous.comp continuous_inr
  have hbij : Function.Bijective θ := by
    refine ⟨fun a a' e => Sum.inr_injective (Θ.injective ((hθ a).trans (e ▸ (hθ a').symm))),
      fun b => ?_⟩
    obtain ⟨u | a, hu⟩ := Θ.surjective (Sum.inr b)
    · exact absurd ((h u).symm.trans hu) Sum.inl_ne_inr
    · exact ⟨a, Sum.inr_injective ((hθ a).symm.trans hu)⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hbij), hθ⟩

namespace SystemOfFields

variable {N : ℕ} (S : SystemOfFields N)

/-- Gluing along a decomposition preceded by a homeomorphism. -/
theorem glueAlong_append_homeo : ∀ {k : ℕ} {X Z W : Manifold k} (e : X ≃ₜ Z)
    (d : GluingSequence Z W) (x : S.Field X),
    S.glueAlong ((GluingSequence.homeo e).append d) x = S.glueAlong d (S.map e x)
  | _, _, _, _, e, .homeo e', x => congrArg some (S.map_trans e e' x)
  | _, _, _, _, e, .glue (Z := Y) g h, x => by
    show (S.glue (g.precomp e) x).bind _ = (S.glue g (S.map e x)).bind _
    congr 1
    rw [S.glue_map (g.precomp e) g e (Homeomorph.refl Y) (fun p => rfl) x]
    cases S.glue (g.precomp e) x with
    | none => rfl
    | some w => exact congrArg some (S.map_refl Y w).symm

variable (K : Type w) [CommRing K]

/-- The coefficient of `r'` in `u` with `r` is `u` or zero. -/
theorem slice_withField {P R : Manifold k} (r r' : S.Field R) (u : S.LinearFields K P)
    [Decidable (r' = r)] :
    S.slice K r' (S.withField K r u) = if r' = r then u else 0 := by
  have hinj : ∀ r : S.Field R, Function.Injective fun p => S.sumEquiv P R (p, r) :=
    fun r a b hab => (Prod.ext_iff.1 ((S.sumEquiv P R).injective hab)).1
  refine Finsupp.ext fun p => ?_
  split_ifs with hr
  · subst hr
    exact Finsupp.mapDomain_apply (hinj _) u p
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨q, hq⟩
    exact hr (Prod.ext_iff.1 ((S.sumEquiv P R).injective hq)).2.symm

/-- A combination on a disjoint union is the sum over the fields on the second part. -/
theorem exists_sum_withField {P R : Manifold k} (z : S.LinearFields K (P.sum R)) :
    ∃ F : Finset (S.Field R), z = ∑ r ∈ F, S.withField K r (S.slice K r z) := by
  classical
  refine ⟨z.support.image fun s => ((S.sumEquiv P R).symm s).2, Finsupp.ext fun s => ?_⟩
  obtain ⟨⟨p₀, r₀⟩, rfl⟩ := (S.sumEquiv P R).surjective s
  have hinj : ∀ r : S.Field R, Function.Injective fun p => S.sumEquiv P R (p, r) :=
    fun r a b hab => (Prod.ext_iff.1 ((S.sumEquiv P R).injective hab)).1
  symm
  refine (Finsupp.finsetSum_apply _ _ _).trans ((Finset.sum_eq_single r₀ ?_ ?_).trans ?_)
  · intro r _ hr
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨p, hp⟩
    exact hr (Prod.ext_iff.1 ((S.sumEquiv P R).injective hp)).2
  · intro hr
    refine (Finsupp.mapDomain_apply (hinj r₀) _ p₀).trans
      (Finsupp.notMem_support_iff.1 fun hs => ?_)
    have hs' : S.sumEquiv P R (p₀, r₀) ∈ z.support :=
      Finsupp.mem_support_iff.2 (Finsupp.mem_support_iff.1 hs :)
    exact hr (Finset.mem_image.2 ⟨_, hs', by simp⟩)
  · exact Finsupp.mapDomain_apply (hinj r₀) _ p₀

end SystemOfFields

namespace SystemOfFields.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- Gluing carries a relation on a ball component into the relations on the ball component that
receives it, by the ideal property and the compatibility of gluing with disjoint unions. -/
theorem map_restrictionMem_le {P R X Q R' Z : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (e : P.sum R ≃ₜ X) (e' : Q.sum R' ≃ₜ Z) (h : GluingSequence X Z)
    (himg : ∀ p, h.proj (e (Sum.inl p)) ∈ range fun q => e' (Sum.inl q)) :
    (S.restrictionMem K U.rel hP e).map (S.glueLinear K h) ≤
      S.restrictionMem K U.rel hQ e' := by
  classical
  obtain ⟨X₁, X₂, ψ, h₁, h₂, hp₁, hp₂, hS⟩ := h.exists_split e'
  have hι : ∀ p, ∃ a, ψ (Sum.inl a) = e (Sum.inl p) := fun p => by
    obtain ⟨a | b, hu⟩ := ψ.surjective (e (Sum.inl p))
    · exact ⟨a, hu⟩
    · obtain ⟨q, hq⟩ := himg p
      rw [← hu, hp₂] at hq
      exact absurd (e'.injective hq) Sum.inl_ne_inr
  choose ι hι using hι
  have hψl : IsOpenEmbedding fun a : X₁ => ψ (Sum.inl a) :=
    ψ.isOpenEmbedding.comp IsOpenEmbedding.inl
  have hιc : Continuous ι := hψl.isEmbedding.continuous_iff.2
    (by rw [show (fun a : X₁ => ψ (Sum.inl a)) ∘ ι = e ∘ Sum.inl from funext hι]
        exact e.continuous.comp continuous_inl)
  have hιo : IsOpenEmbedding ι := IsOpenEmbedding.of_comp ι hψl (by
    rw [show (fun a : X₁ => ψ (Sum.inl a)) ∘ ι = e ∘ Sum.inl from funext hι]
    exact e.isOpenEmbedding.comp IsOpenEmbedding.inl)
  obtain ⟨R₁, e₁, he₁⟩ := Manifold.exists_complement ⟨ι, hιc⟩ hιo
  let a₁ : (P.sum R₁).sum X₂ ≃ₜ P.sum (R₁.sum X₂) := Homeomorph.sumAssoc P R₁ X₂
  let c₁ : (P.sum R₁).sum X₂ ≃ₜ X₁.sum X₂ := e₁.sumCongr (Homeomorph.refl X₂)
  obtain ⟨θ, hθ⟩ := exists_homeomorph_inr (a₁.symm.trans (c₁.trans (ψ.trans e.symm)))
    fun p => by
      show e.symm (ψ (Sum.inl (e₁ (Sum.inl p)))) = _
      rw [he₁]
      exact (congrArg e.symm (hι p)).trans (e.symm_apply_apply _)
  let b₁ : P.sum (R₁.sum X₂) ≃ₜ P.sum R := (Homeomorph.refl P).sumCongr θ
  let H : GluingSequence (P.sum R₁) Q := (GluingSequence.homeo e₁).append h₁
  rintro _ ⟨x, hx, rfl⟩
  refine (Submodule.mem_iInf _).2 fun r' => ?_
  -- one field on the part outside `P`
  suffices key : ∀ (r : S.Field R) (b : S.Field P.boundary) (u : S.LinearFields K P),
      u ∈ U.rel P hP b →
        (S.slice K r' ∘ₗ S.mapLinear K e'.symm)
            (S.glueLinear K h (S.mapLinear K e (S.withField K r u))) ∈ ⨆ b', U.rel Q hQ b' by
    have hx' : x = S.mapLinear K e (S.mapLinear K e.symm x) := by
      show x = Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
      rw [← Finsupp.mapDomain_comp]
      conv_lhs => rw [← Finsupp.mapDomain_id (v := x)]
      congr 1
      funext a
      rw [id_eq, Function.comp_apply, ← S.map_trans, Homeomorph.symm_trans_self, S.map_refl]
    obtain ⟨F, hF⟩ := S.exists_sum_withField K (S.mapLinear K e.symm x)
    rw [Submodule.mem_comap, hx', hF, map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hr : S.slice K r (S.mapLinear K e.symm x) ∈ ⨆ b, U.rel P hP b :=
      (Submodule.mem_iInf _).1 hx r
    generalize S.slice K r (S.mapLinear K e.symm x) = u at hr ⊢
    induction hr using Submodule.iSup_induction' with
    | mem b u hu => exact key r b u hu
    | zero => simp only [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => simp only [map_add]; exact add_mem hu hv
  intro r b u hu
  obtain ⟨⟨r₁, x₂⟩, hr⟩ := (S.sumEquiv R₁ X₂).surjective ((S.map θ).symm r)
  have hr : r = S.map θ (S.sumEquiv R₁ X₂ (r₁, x₂)) := by rw [hr, Equiv.apply_symm_apply]
  have hfield : ∀ p, S.map e (S.sumEquiv P R (p, r)) =
      S.map ψ (S.sumEquiv X₁ X₂ (S.map e₁ (S.sumEquiv P R₁ (p, r₁)), x₂)) := fun p => by
    have h1 : S.sumEquiv P R (p, r) =
        S.map b₁ (S.map a₁ (S.sumEquiv (P.sum R₁) X₂ (S.sumEquiv P R₁ (p, r₁), x₂))) := by
      rw [S.map_sumAssoc, S.map_sumEquiv, S.map_refl, hr]
    have h2 : S.sumEquiv X₁ X₂ (S.map e₁ (S.sumEquiv P R₁ (p, r₁)), x₂) =
        S.map c₁ (S.sumEquiv (P.sum R₁) X₂ (S.sumEquiv P R₁ (p, r₁), x₂)) := by
      rw [S.map_sumEquiv, S.map_refl]
    rw [h1, h2, ← S.map_trans, ← S.map_trans, ← S.map_trans]
    refine congrArg (fun f => S.map f _) (Homeomorph.ext fun v => ?_)
    rcases v with (v | v) | v
    · show e (Sum.inl v) = ψ (Sum.inl (e₁ (Sum.inl v)))
      rw [he₁]
      exact (hι v).symm
    · show e (Sum.inr (θ (Sum.inl v))) = ψ (Sum.inl (e₁ (Sum.inr v)))
      exact (congrArg e (hθ _).symm).trans (e.apply_symm_apply _)
    · show e (Sum.inr (θ (Sum.inr v))) = ψ (Sum.inr v)
      exact (congrArg e (hθ _).symm).trans (e.apply_symm_apply _)
  have hterm : S.glueLinear K h (S.mapLinear K e (S.withField K r u)) =
      (S.glueAlong h₂ x₂).elim 0 fun q₂ =>
        S.mapLinear K e' (S.withField K q₂ (S.glueLinear K H (S.withField K r₁ u))) := by
    clear hu
    induction u using Finsupp.induction_linear with
    | zero => cases S.glueAlong h₂ x₂ <;> simp
    | add u v hu' hv' =>
      simp only [map_add, hu', hv']
      cases S.glueAlong h₂ x₂ <;> simp
    | single p t =>
      simp only [SystemOfFields.withField, SystemOfFields.mapLinear, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, SystemOfFields.glueLinear, Finsupp.linearCombination_single,
        hfield, hS, H, S.glueAlong_append_homeo]
      cases S.glueAlong h₁ (S.map e₁ (S.sumEquiv P R₁ (p, r₁))) <;>
        cases S.glueAlong h₂ x₂ <;> simp
  rw [hterm]
  cases S.glueAlong h₂ x₂ with
  | none => simp
  | some q₂ =>
    have hback : ∀ z, S.mapLinear K e'.symm (S.mapLinear K e' z) = z := fun z => by
      show Finsupp.mapDomain _ (Finsupp.mapDomain _ z) = z
      rw [← Finsupp.mapDomain_comp]
      convert Finsupp.mapDomain_id using 2
      funext a
      rw [id_eq, Function.comp_apply, ← S.map_trans, Homeomorph.self_trans_symm, S.map_refl]
    rw [Option.elim_some, LinearMap.comp_apply, hback, S.slice_withField]
    split_ifs
    · exact U.ideal hP hQ H b u r₁ hu
    · exact zero_mem _

end SystemOfFields.LocalRelations

end BlobComplex

end
