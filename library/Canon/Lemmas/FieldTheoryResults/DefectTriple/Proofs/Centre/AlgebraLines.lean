/-
Extension of coCartesian sections from a full part that contains a strongly initial vertex.
-/
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex

/-!
# CoCartesian sections extend from a full part with an initial vertex

Let `q : V ⟶ S` be a coCartesian fibration over a quasicategory, `z` a strongly initial vertex of
`L` and `U` a full simplicial subset of `L` containing `z`.  The contraction of `L` onto `z` keeps
`U`, so families of sections on `U` with coCartesian edges extend to families on `L`, given
extensions over part of the parameters being kept (compare Lurie, *Higher topos theory*,
Proposition 4.3.2.15, for the inclusion of an initial vertex).

## Main results

* `FieldTheoryResults.DefectTriple.exists_coCartesian_line_extension`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {L : SSet.{u}} {z : L _⦋0⦌} {P : L _⦋0⦌ → Prop}

/-- A contraction onto a vertex of a full part keeps the full part. -/
theorem range_contraction_le_fullSubcomplex_o {c : L ⊗ Δ[1] ⟶ L} (hc₀ : ι₀ ≫ c = SSet.const z)
    (hc₁ : ι₁ ≫ c = 𝟙 L) (hP : P z) :
    Subcomplex.range ((L.fullSubcomplex_o P).ι ▷ Δ[1] ≫ c) ≤ L.fullSubcomplex_o P := by
  have hv : ∀ (x : L _⦋0⦌) (s : (Δ[1] : SSet.{u}) _⦋0⦌), P x → P (c.app _ (x, s)) := by
    intro x s hx
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective s
    match j with
    | 0 =>
      exact (congrArg P ((ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ _) x).trans
        (SSet.const_app_vertex z x))).mpr hP
    | 1 =>
      refine (congrArg P ?_).mpr hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ _) x
  rintro d _ ⟨⟨⟨a, ha⟩, s⟩, rfl⟩ k
  exact (congrArg P (NatTrans.naturality_apply c (SimplexCategory.const ⦋0⦌ d.unop k).op
    ((a, s) : (L ⊗ Δ[1]).obj d))).mp (hv _ _ (ha k))

variable {V S T₀ T : SSet.{u}} {q : V ⟶ S}

/-- **CoCartesian sections extend from a full part with a strongly initial vertex.** -/
theorem exists_coCartesian_line_extension [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hz : IsStronglyInitial z) (hP : P z) (w : L ⟶ S) (i : T₀ ⟶ T) [Mono i] (f₀ : L ⊗ T₀ ⟶ V)
    (f₁ : (L.fullSubcomplex_o P : SSet.{u}) ⊗ T ⟶ V) (h₀ : f₀ ≫ q = fst L T₀ ≫ w)
    (h₁ : f₁ ≫ q = fst (L.fullSubcomplex_o P : SSet.{u}) T ≫ (L.fullSubcomplex_o P).ι ≫ w)
    (h : (L.fullSubcomplex_o P).ι ▷ T₀ ≫ f₀ = (L.fullSubcomplex_o P : SSet.{u}) ◁ i ≫ f₁)
    (hf₀ : ∀ (e : L _⦋1⦌) (t : T₀ _⦋0⦌), IsCoCartesianEdge q (f₀.app _ (e, T₀.σ 0 t)))
    (hf₁ : ∀ (e : (L.fullSubcomplex_o P : SSet.{u}) _⦋1⦌) (t : T _⦋0⦌),
      IsCoCartesianEdge q (f₁.app _ (e, T.σ 0 t))) :
    ∃ g : L ⊗ T ⟶ V, g ≫ q = fst L T ≫ w ∧ (L.fullSubcomplex_o P).ι ▷ T ≫ g = f₁ ∧
      L ◁ i ≫ g = f₀ ∧ ∀ (e : L _⦋1⦌) (t : T _⦋0⦌),
        IsCoCartesianEdge q (g.app _ (e, T.σ 0 t)) := by
  have := hq.1
  obtain ⟨c, hc₀, hc₁, -⟩ := hz.exists_contraction
  have hcU := range_contraction_le_fullSubcomplex_o hc₀ hc₁ hP
  let U : L.Subcomplex := L.fullSubcomplex_o P
  let cU : (U : SSet.{u}) ⊗ Δ[1] ⟶ (U : SSet.{u}) := Subcomplex.lift _ hcU
  let z' : (U : SSet.{u}) _⦋0⦌ := ⟨z, fun k => by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ k) (𝟙 _), op_id, Functor.map_id_apply]
    exact hP⟩
  let u₁ : L ⊗ T₀ ⟶ L ⊗ T := L ◁ i
  let u₂ : (U : SSet.{u}) ⊗ T ⟶ L ⊗ T := U.ι ▷ T
  have : Mono u₁ := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a b e => Prod.ext (congrArg Prod.fst e :)
      ((mono_iff_injective (i.app d)).1 inferInstance (congrArg Prod.snd e :))
  have : Mono u₂ := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a b e => Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  obtain ⟨m, hm₁, hm₂⟩ := exists_map_on_union u₁ u₂ f₀ f₁ (by
    rintro d ⟨a, t₀⟩ ⟨⟨b, hb⟩, t⟩ e
    obtain rfl : a = b := (congrArg Prod.fst e :)
    obtain rfl : i.app d t₀ = t := (congrArg Prod.snd e :)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d)
      ((⟨a, hb⟩, t₀) : ((U : SSet.{u}) ⊗ T₀).obj d))
  let A : (L ⊗ T).Subcomplex := Subcomplex.range u₁ ⊔ Subcomplex.range u₂
  have hmq : m ≫ q = A.ι ≫ fst L T ≫ w := by
    ext d ⟨y, ⟨⟨a, t⟩, rfl⟩ | ⟨⟨a, t⟩, rfl⟩⟩
    · exact (congrArg (q.app d) (hm₁ d (a, t) _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) ((a, t) : (L ⊗ T₀).obj d))
    · exact (congrArg (q.app d) (hm₂ d (a, t) _)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app h₁ d) ((a, t) : ((U : SSet.{u}) ⊗ T).obj d))
  let C : (L ⊗ T) ⊗ Δ[1] ⟶ L ⊗ T := lift (fst _ _ ▷ Δ[1] ≫ c) (fst _ _ ≫ snd _ _)
  have hCA : Subcomplex.range (A.ι ▷ Δ[1] ≫ C) ≤ A := by
    rintro d _ ⟨⟨⟨y, ⟨⟨a, t⟩, rfl⟩ | ⟨⟨a, t⟩, rfl⟩⟩, s⟩, rfl⟩
    · exact Or.inl ⟨(c.app d (a, s), t), rfl⟩
    · exact Or.inr ⟨(cU.app d (a, s), t), rfl⟩
  let g : (A : SSet.{u}) ⊗ Δ[1] ⟶ V := Subcomplex.lift _ hCA ≫ m
  let a₀ : L ⊗ T ⟶ V := snd L T ≫ lift (SSet.const z') (𝟙 T) ≫ f₁
  have hgl : ∀ d (a : L.obj d) (t : T₀.obj d) (s : (Δ[1] : SSet.{u}).obj d) (hy),
      g.app d (⟨u₁.app d (a, t), hy⟩, s) = f₀.app d (c.app d (a, s), t) := fun d a t s hy =>
    hm₁ d (c.app d (a, s), t) (Or.inl ⟨_, rfl⟩)
  have hgr : ∀ d (a : (U : SSet.{u}).obj d) (t : T.obj d) (s : (Δ[1] : SSet.{u}).obj d) (hy),
      g.app d (⟨u₂.app d (a, t), hy⟩, s) = f₁.app d (cU.app d (a, s), t) := fun d a t s hy =>
    hm₂ d (cU.app d (a, s), t) (Or.inr ⟨_, rfl⟩)
  have hgq : g ≫ q = A.ι ▷ Δ[1] ≫ C ≫ fst L T ≫ w := by
    rw [Category.assoc, hmq, Subcomplex.lift_ι_assoc, Category.assoc]
  have hg₀ : ι₀ ≫ g = A.ι ≫ a₀ := by
    ext d ⟨y, ⟨⟨a, t⟩, rfl⟩ | ⟨⟨a, t⟩, rfl⟩⟩
    · refine (hgl d a t _ _).trans ?_
      refine (congrArg (fun b => f₀.app d (b, t))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) a)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d)
        (((SSet.const z' : T₀ ⟶ (U : SSet.{u})).app d t, t) : ((U : SSet.{u}) ⊗ T₀).obj d)
    · refine (hgr d a t _ _).trans (congrArg (fun b => f₁.app d (b, t)) (Subtype.ext ?_))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) a.1
  obtain ⟨G, hGq, hGg, hG₀, hGe⟩ := hq.exists_coCartesian_homotopy_of_mono A.ι a₀
    (C ≫ fst L T ≫ w) g
    (by
      ext d ⟨a, t⟩
      exact (congrArg (w.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) a)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d)
          (((SSet.const z' : T ⟶ (U : SSet.{u})).app d t, t) : ((U : SSet.{u}) ⊗ T).obj d)).symm)
    hgq hg₀ fun k => by
      rw [component_eq_app_σ]
      obtain ⟨y, ⟨⟨a, t⟩, rfl⟩ | ⟨⟨a, t⟩, rfl⟩⟩ := k
      · exact (congrArg (IsCoCartesianEdge q) (hgl _ (L.σ 0 a) (T₀.σ 0 t) _ _
          |> fun e => (congrArg (fun y => g.app _ (y, yonedaEquiv (𝟙 Δ[1]))) (Subtype.ext
            (σ_naturality_apply u₁ 0 ((a, t) : (L ⊗ T₀) _⦋0⦌)).symm :
            (A : SSet.{u}).σ 0 ⟨_, _⟩ = ⟨u₁.app _ (L.σ 0 a, T₀.σ 0 t), Or.inl ⟨_, rfl⟩⟩)).trans
              e)).mpr (hf₀ _ t)
      · exact (congrArg (IsCoCartesianEdge q) (hgr _ ((U : SSet.{u}).σ 0 a) (T.σ 0 t) _ _
          |> fun e => (congrArg (fun y => g.app _ (y, yonedaEquiv (𝟙 Δ[1]))) (Subtype.ext
            (σ_naturality_apply u₂ 0 ((a, t) : ((U : SSet.{u}) ⊗ T) _⦋0⦌)).symm :
            (A : SSet.{u}).σ 0 ⟨_, _⟩ =
              ⟨u₂.app _ ((U : SSet.{u}).σ 0 a, T.σ 0 t), Or.inr ⟨_, rfl⟩⟩)).trans e)).mpr
                (hf₁ _ t)
  have hG' : ∀ {d} (y : (L ⊗ T).obj d) (hy : y ∈ A.obj d),
      (ι₁ ≫ G).app d y = (ι₁ ≫ g).app d ⟨y, hy⟩ := fun {d} y hy =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hGg d)
      ((ι₁ : (A : SSet.{u}) ⟶ _).app d ⟨y, hy⟩)
  have hC₁ : ι₁ ≫ C ≫ fst L T = fst L T := by
    ext d ⟨a, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ d) a
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hGq, reassoc_of% hC₁], ?_, ?_, fun e t => ?_⟩
  · ext d ⟨a, t⟩
    refine (hG' (u₂.app d (a, t)) (Or.inr ⟨_, rfl⟩)).trans ((hgr d a t _ _).trans ?_)
    refine congrArg (fun b => f₁.app d (b, t)) (Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ d) a.1
  · ext d ⟨a, t⟩
    refine (hG' (u₁.app d (a, t)) (Or.inl ⟨_, rfl⟩)).trans ((hgl d a t _ _).trans ?_)
    exact congrArg (fun b => f₀.app d (b, t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ d) a)
  · let d₁ : (L ⊗ T) _⦋1⦌ := (e, T.σ 0 t)
    have hcomp : ∀ y : (L ⊗ T) _⦋0⦌,
        IsCoCartesianEdge q (G.app _ ((L ⊗ T).σ 0 y, yonedaEquiv (𝟙 Δ[1]))) := fun y => by
      rw [← component_eq_app_σ]
      exact hGe y
    have hdiag : IsCoCartesianEdge q (G.app _ (d₁, yonedaEquiv (𝟙 Δ[1]))) := by
      rw [← δ_one_cylinderUpper, δ_naturality_apply]
      refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
      · rw [← δ_naturality_apply, δ_two_cylinderUpper]
        exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ _) d₁).trans
          (σ_naturality_apply (lift (SSet.const z') (𝟙 T) ≫ f₁) 0 t)).symm ▸
            isCoCartesianEdge_σ hq.1 _
      · rw [← δ_naturality_apply, δ_zero_cylinderUpper]
        exact hcomp _
    change IsCoCartesianEdge q (G.app _ ((ι₁ : L ⊗ T ⟶ _).app _ d₁))
    rw [← δ_zero_cylinderLower, δ_naturality_apply]
    refine IsCoCartesianEdge.second_of_triangle hq.1 _ ?_ ?_
    · rw [← δ_naturality_apply, δ_two_cylinderLower]
      exact hcomp _
    · rw [← δ_naturality_apply, δ_one_cylinderLower]
      exact hdiag

end FieldTheoryResults.DefectTriple

end
