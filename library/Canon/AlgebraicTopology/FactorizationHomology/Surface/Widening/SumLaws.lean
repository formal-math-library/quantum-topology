import Canon.AlgebraicTopology.FactorizationHomology.Surface.Widening.FurtherChecks

namespace OrientedMfldCorners

open CategoryTheory Topology
open scoped ContDiff Manifold

/-- The quadrant model with corners `ℝ²_{≥0}`. -/
local notation "𝓠" => modelWithCornersEuclideanQuadrant 2

/-- Two embeddings `i : X ⟶ Z` and `j : Y ⟶ Z` with disjoint images are the restrictions to the
summands of one embedding `X ⊔ Y ⟶ Z`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered
(auxiliary; this lemma is not printed; the printed notion is the disjoint union).
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_hom_sum_of_disjoint {X Y Z : OrientedMfldCorners} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : Disjoint (Set.range i.1) (Set.range j.1)) :
    ∃ k : disjointUnion X Y ⟶ Z, inl X Y ≫ k = i ∧ inr X Y ≫ k = j := by
  have hcancel : ∀ s t : SignType, s ≠ 0 → s = s * t → t = 1 := by decide
  let F : (disjointUnion X Y).carrier → Z.carrier := Sum.elim i.1 j.1
  have hinj : Function.Injective F := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (i.2.1.injective hab)
    · exact (Set.disjoint_left.1 h ⟨a, rfl⟩ ⟨b, hab.symm⟩).elim
    · exact (Set.disjoint_left.1 h ⟨b, rfl⟩ ⟨a, hab⟩).elim
    · exact congrArg Sum.inr (j.2.1.injective hab)
  have hloc : IsLocalDiffeomorph 𝓠 𝓠 ∞ F := by
    rintro (a | a)
    · exact CornerDisc.isLocalDiffeomorphAt_of_comp (inl X Y).2.2.1 (i.2.2.1 a) (fun _ => rfl)
    · exact CornerDisc.isLocalDiffeomorphAt_of_comp (inr X Y).2.2.1 (j.2.2.1 a) (fun _ => rfl)
  have hsign (p) : Z.sign (F p) = (disjointUnion X Y).sign p * cornerJacobianSign F p := by
    rcases p with a | a
    · have hc := CornerDisc.cornerJacobianSign_comp (inl X Y).2.2.1 hloc a
      have h1 : cornerJacobianSign (inl X Y).1 a = 1 :=
        hcancel _ _ (X.sign_ne_zero a) ((inl X Y).2.2.2 a)
      rw [h1, mul_one] at hc
      exact (i.2.2.2 a).trans (congrArg _ hc)
    · have hc := CornerDisc.cornerJacobianSign_comp (inr X Y).2.2.1 hloc a
      have h1 : cornerJacobianSign (inr X Y).1 a = 1 :=
        hcancel _ _ (Y.sign_ne_zero a) ((inr X Y).2.2.2 a)
      rw [h1, mul_one] at hc
      exact (j.2.2.2 a).trans (congrArg _ hc)
  exact ⟨⟨F, i.2.1.sumElim j.2.1 hinj, hloc, hsign⟩, rfl, rfl⟩

/-- Two embeddings `i : X ⟶ Z` and `j : Y ⟶ Z` with disjoint images covering `Z` exhibit `Z` as
`X ⊔ Y`: some isomorphism `X ⊔ Y ≅ Z` restricts to `i` and `j` on the summands.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered
(auxiliary; this lemma is not printed; the printed notion is the disjoint union).
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_iso_sum_of_cover {X Y Z : OrientedMfldCorners} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : Disjoint (Set.range i.1) (Set.range j.1))
    (hcov : Set.range i.1 ∪ Set.range j.1 = Set.univ) :
    ∃ e : disjointUnion X Y ≅ Z, inl X Y ≫ e.hom = i ∧ inr X Y ≫ e.hom = j := by
  obtain ⟨k, hki, hkj⟩ := exists_hom_sum_of_disjoint i j h
  have hsurj : Function.Surjective k.1 := by
    intro z
    have hz : z ∈ Set.range i.1 ∪ Set.range j.1 := hcov ▸ Set.mem_univ z
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, congrFun (congrArg Subtype.val hki) a⟩
    · exact ⟨Sum.inr b, congrFun (congrArg Subtype.val hkj) b⟩
  have hloc : IsLocalDiffeomorph 𝓠 𝓠 ∞ k.1 := k.2.2.1
  let D := hloc.diffeomorphOfBijective ⟨k.2.1.injective, hsurj⟩
  have hDF : (D.symm : Z.carrier → _) ∘ k.1 = id := funext fun p => D.symm_apply_apply p
  have hsignInv (z : Z.carrier) :
      (disjointUnion X Y).sign (D.symm z) = Z.sign z * cornerJacobianSign D.symm z := by
    obtain ⟨w, rfl⟩ := hsurj z
    have hw : D.symm (k.1 w) = w := D.symm_apply_apply w
    have hc := CornerDisc.cornerJacobianSign_comp hloc D.symm.isLocalDiffeomorph w
    have hid : cornerJacobianSign ((D.symm : Z.carrier → _) ∘ k.1) w = 1 := by
      rw [hDF]
      unfold cornerJacobianSign
      erw [mfderiv_id]
      exact (congrArg _ LinearMap.det_id).trans sign_one
    rw [hw, k.2.2.2 w, mul_assoc, mul_comm (cornerJacobianSign k.1 w), ← hc, hid, mul_one]
  exact ⟨{ hom := k
           inv := ⟨D.symm, D.symm.toHomeomorph.isOpenEmbedding, D.symm.isLocalDiffeomorph,
             hsignInv⟩
           hom_inv_id := Subtype.ext hDF
           inv_hom_id := Subtype.ext (funext fun z => D.apply_symm_apply z) }, hki, hkj⟩

/-- The tensor of two embeddings: `f : M ⟶ M'` and `g : N ⟶ N'` give an embedding
`M ⊔ N ⟶ M' ⊔ N'` that is `f` on the first summand and `g` on the second.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_tensorHom_sum {M N M' N' : OrientedMfldCorners} (f : M ⟶ M') (g : N ⟶ N') :
    ∃ h : disjointUnion M N ⟶ disjointUnion M' N',
      inl M N ≫ h = f ≫ inl M' N' ∧ inr M N ≫ h = g ≫ inr M' N' :=
  exists_hom_sum_of_disjoint _ _ (Set.disjoint_left.2 (by
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl hb))

/-- The symmetry of the disjoint union: `M ⊔ N ≅ N ⊔ M`, exchanging the summands.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_braiding_sum (M N : OrientedMfldCorners) :
    ∃ e : disjointUnion M N ≅ disjointUnion N M,
      inl M N ≫ e.hom = inr N M ∧ inr M N ≫ e.hom = inl N M :=
  exists_iso_sum_of_cover _ _ Set.isCompl_range_inl_range_inr.disjoint.symm
    ((Set.union_comm _ _).trans Set.range_inl_union_range_inr)

/-- The empty surface is a right unit of the disjoint union: `M ⊔ ∅ ≅ M`, the identity on `M`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_rightUnitor_empty (M : OrientedMfldCorners) :
    ∃ e : disjointUnion M empty ≅ M, inl M empty ≫ e.hom = 𝟙 M := by
  obtain ⟨e, he, -⟩ := exists_iso_sum_of_cover (𝟙 M)
    (⟨fun x => x.elim, .of_isEmpty _, fun x => x.elim, fun x => x.elim⟩ : empty ⟶ M)
    (Set.disjoint_left.2 (by rintro _ _ ⟨b, -⟩; exact Empty.elim b))
    (Set.eq_univ_of_forall fun z => Or.inl ⟨z, rfl⟩)
  exact ⟨e, he⟩

/-- The empty surface is a left unit of the disjoint union: `∅ ⊔ M ≅ M`, the identity on `M`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_leftUnitor_empty (M : OrientedMfldCorners) :
    ∃ e : disjointUnion empty M ≅ M, inr empty M ≫ e.hom = 𝟙 M := by
  obtain ⟨e, -, he⟩ := exists_iso_sum_of_cover
    (⟨fun x => x.elim, .of_isEmpty _, fun x => x.elim, fun x => x.elim⟩ : empty ⟶ M) (𝟙 M)
    (Set.disjoint_left.2 (by rintro _ ⟨b, -⟩; exact Empty.elim b))
    (Set.eq_univ_of_forall fun z => Or.inr ⟨z, rfl⟩)
  exact ⟨e, he⟩

/-- The disjoint union is associative: `(M ⊔ N) ⊔ P ≅ M ⊔ (N ⊔ P)`, the identity on each of the
three summands.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-con-categories-of-framed-oriented-2-manifolds-with-corners. -/
theorem exists_associator_sum (M N P : OrientedMfldCorners) :
    ∃ e : disjointUnion (disjointUnion M N) P ≅ disjointUnion M (disjointUnion N P),
      inl M N ≫ inl (disjointUnion M N) P ≫ e.hom = inl M (disjointUnion N P) ∧
      inr M N ≫ inl (disjointUnion M N) P ≫ e.hom = inl N P ≫ inr M (disjointUnion N P) ∧
      inr (disjointUnion M N) P ≫ e.hom = inr N P ≫ inr M (disjointUnion N P) := by
  obtain ⟨k, hk₁, hk₂⟩ := exists_hom_sum_of_disjoint (inl M (disjointUnion N P))
    (inl N P ≫ inr M (disjointUnion N P))
    (Set.disjoint_left.2 (by
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl hb))
  have hk (p : (disjointUnion M N).carrier) :
      k.1 p = Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b)) p := by
    rcases p with a | b
    · exact congrFun (congrArg Subtype.val hk₁) a
    · exact congrFun (congrArg Subtype.val hk₂) b
  obtain ⟨e, he₁, he₂⟩ := exists_iso_sum_of_cover k (inr N P ≫ inr M (disjointUnion N P))
    (Set.disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩ ⟨c, hc⟩
      rw [hk p] at hc
      rcases p with a | b
      · exact Sum.inr_ne_inl hc
      · exact Sum.inr_ne_inl (Sum.inr_injective hc)))
    (Set.eq_univ_of_forall (by
      rintro (a | b | c)
      · exact Or.inl ⟨Sum.inl a, hk _⟩
      · exact Or.inl ⟨Sum.inr b, hk _⟩
      · exact Or.inr ⟨c, rfl⟩))
  refine ⟨e, ?_, ?_, he₂⟩
  · rw [he₁]; exact hk₁
  · rw [he₁]; exact hk₂

end OrientedMfldCorners
