import Canon.Lemmas.ComplementaryLemmas.Koszul.Cochain

/-!
# Direct sums of complexes with an action of the Koszul complex
-/

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace ComplementaryLemmas.Koszul

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] [HasBinaryBiproducts C]
  {ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)} (F G : KoszulModule ρ)

/-- The action on a direct sum. -/
noncomputable def sumAct (x : V) :
    Cochain (F.complex ⊞ G.complex) (F.complex ⊞ G.complex) (-1) :=
  (Cochain.ofHom biprod.fst).comp ((act F x).comp (Cochain.ofHom biprod.inl) (add_zero (-1)))
      (zero_add (-1)) +
    (Cochain.ofHom biprod.snd).comp ((act G x).comp (Cochain.ofHom biprod.inr) (add_zero (-1)))
      (zero_add (-1))

/-- The direct sum of two complexes with an action. -/
noncomputable def sum : KoszulModule ρ :=
  ofCochain (F.complex ⊞ G.complex) (sumAct F G)
    (fun x => by
      simp only [sumAct, δ_add, δ_ofHom_comp, δ_comp_ofHom, δ_act, ← Cochain.ofHom_comp,
        ← Cochain.ofHom_add, natEnd_naturality]
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total,
        Category.id_comp])
    (fun x y => by
      simp only [sumAct, act_add, Cochain.add_comp, Cochain.comp_add]
      abel)
    (fun c x => by
      simp only [sumAct, act_smul, Cochain.smul_comp, Cochain.comp_smul, smul_add])
    (fun x => by
      refine Cochain.ext _ _ fun p q h => ?_
      have hF := Cochain.congr_v (act_comp_act F x) p q h
      have hG := Cochain.congr_v (act_comp_act G x) p q h
      rw [Cochain.comp_v _ _ _ p (p - 1) q (by lia) (by lia), Cochain.zero_v] at hF hG ⊢
      simp only [sumAct, Cochain.add_v, Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
        Cochain.ofHom_v, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      simp only [HomologicalComplex.biprod_inl_fst_f_assoc,
        HomologicalComplex.biprod_inl_snd_f_assoc, HomologicalComplex.biprod_inr_fst_f_assoc,
        HomologicalComplex.biprod_inr_snd_f_assoc, zero_comp, comp_zero, add_zero, reassoc_of% hF,
        reassoc_of% hG])

/-- The action on the direct sum. -/
theorem act_sum (x : V) : act (sum F G) x = sumAct F G x :=
  act_ofCochain _ _ _ _ _ _ x

variable {F G} {K : KoszulModule ρ}

/-- The first projection commutes with the actions. -/
theorem sumAct_comp_fst (x : V) :
    (sumAct F G x).comp (Cochain.ofHom biprod.fst) (add_zero (-1)) =
      (Cochain.ofHom biprod.fst).comp (act F x) (zero_add (-1)) := by
  refine Cochain.ext _ _ fun p q h => ?_
  simp [sumAct]

/-- The map of complexes to a direct sum given by two morphisms commutes with the actions. -/
theorem lift_comp_sumAct (f : K ⟶ F) (g : K ⟶ G) (x : V) :
    (act K x).comp (Cochain.ofHom (biprod.lift f.1 g.1)) (add_zero (-1)) =
      (Cochain.ofHom (biprod.lift f.1 g.1)).comp (sumAct F G x) (zero_add (-1)) := by
  refine Cochain.ext _ _ fun p q h => ?_
  have hf := Cochain.congr_v (act_comp_hom f x) p q h
  have hg := Cochain.congr_v (act_comp_hom g x) p q h
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at hf hg
  refine HomologicalComplex.biprodX_ext_to ?_ ?_
  · simp [sumAct, hf]
  · simp [sumAct, hg]

/-- The map of complexes from a direct sum given by two morphisms commutes with the actions. -/
theorem sumAct_comp_desc (f : F ⟶ K) (g : G ⟶ K) (x : V) :
    (sumAct F G x).comp (Cochain.ofHom (biprod.desc f.1 g.1)) (add_zero (-1)) =
      (Cochain.ofHom (biprod.desc f.1 g.1)).comp (act K x) (zero_add (-1)) := by
  refine Cochain.ext _ _ fun p q h => ?_
  have hf := Cochain.congr_v (act_comp_hom f x) p q h
  have hg := Cochain.congr_v (act_comp_hom g x) p q h
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at hf hg
  refine HomologicalComplex.biprodX_ext_from ?_ ?_
  · simp [sumAct, hf]
  · simp [sumAct, hg]

/-- The first projection of a direct sum. -/
noncomputable def sumFst : sum F G ⟶ F :=
  homMk biprod.fst fun x =>
    (congrArg (fun z : Cochain (F.complex ⊞ G.complex) (F.complex ⊞ G.complex) (-1) =>
      z.comp (Cochain.ofHom biprod.fst) (add_zero (-1))) (act_sum F G x)).trans (sumAct_comp_fst x)

/-- The morphism to a direct sum given by two morphisms. -/
noncomputable def sumLift (f : K ⟶ F) (g : K ⟶ G) : K ⟶ sum F G :=
  homMk (biprod.lift f.1 g.1) fun x => (lift_comp_sumAct f g x).trans
    (congrArg (fun z : Cochain (F.complex ⊞ G.complex) (F.complex ⊞ G.complex) (-1) =>
      (Cochain.ofHom (biprod.lift f.1 g.1)).comp z (zero_add (-1))) (act_sum F G x)).symm

/-- The morphism from a direct sum given by two morphisms. -/
noncomputable def sumDesc (f : F ⟶ K) (g : G ⟶ K) : sum F G ⟶ K :=
  homMk (biprod.desc f.1 g.1) fun x =>
    (congrArg (fun z : Cochain (F.complex ⊞ G.complex) (F.complex ⊞ G.complex) (-1) =>
      z.comp (Cochain.ofHom (biprod.desc f.1 g.1)) (add_zero (-1))) (act_sum F G x)).trans
        (sumAct_comp_desc f g x)

end ComplementaryLemmas.Koszul
