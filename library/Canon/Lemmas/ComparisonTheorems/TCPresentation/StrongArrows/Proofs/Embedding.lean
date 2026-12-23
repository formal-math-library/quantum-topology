/-
The strong part of the composite algebras in rows is the double category of strong arrows.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.StrongArrows.Part
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.DoubleCategory
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Conservative
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.LevelValues
import Canon.Lemmas.InfinityCat.CoreEdges

/-!
# Algebras in the categories of strong arrows as chains of maps between algebras

Let `π` be the rows of a symmetric monoidal `(∞, 1 + m)`-category that are compatible with colimits.
The chains of maps between composite algebras in the rows, with the isomorphisms that are strong at
the vertices of the chains, are the composite algebras in the categories of strong arrows.

## Main results

* `ComparisonTheorems.TCPresentation.StrongArrows.range_core_toChains`: the case of a single level.
* `ComparisonTheorems.TCPresentation.StrongArrows.isStrongAlgebras_strongPart`: the case of the `Γ`-object
  of composite algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet (Subcomplex Edge)
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation.StrongArrows

/-- Composition with a monomorphism on the algebras in a power is a monomorphism. -/
theorem mono_ihom_map_whiskerRight {A O N V W : SSet.{u}} (d : V ⟶ W) [Mono d] :
    Mono ((ihom O).map ((ihom A).map d ▷ N)) := by
  have : Mono ((ihom A).map d ▷ N) := ⟨fun g h e => CartesianMonoidalCategory.hom_ext _ _ (by
      rw [← cancel_mono ((ihom A).map d)]
      simpa using congrArg (· ≫ fst _ _) e) (by simpa using congrArg (· ≫ snd _ _) e)⟩
  infer_instance

/-- The edges of the core of a quasicategory are invertible. -/
theorem isInvertibleEdge_of_mem_core {Q : SSet.{u}} [SSet.Quasicategory Q] {z : Q _⦋1⦌}
    (hz : z ∈ (SSet.core Q).obj (op ⦋1⦌)) : IsInvertibleEdge (Edge.mk' z) := by
  rw [← core_eq_core] at hz
  refine isInvertibleEdge_of_edge_eq ?_ (hz (𝟙 _))
  exact Functor.map_id_apply Q _ z

/-- Isomorphisms of diagrams with values in a part have their values in this part. -/
theorem valuesPart_evalAt {A B J : SSet.{u}} {d : A ⟶ B} {r : B ⟶ A} (hr : d ≫ r = 𝟙 A)
    (v : J _⦋0⦌) : ((valuesPart d J).ι ≫ (SSet.core _).ι ≫ evalAt v B) ≫ r ≫ d =
      (valuesPart d J).ι ≫ (SSet.core _).ι ≫ evalAt v B := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨a, ha⟩ := mem_valuesPart.1 x.2 v
  refine (congrArg (fun b => d.app Δ (r.app Δ b)) ha.symm).trans (Eq.trans ?_ ha)
  exact congrArg (d.app Δ) (congrArg (fun φ => φ.app Δ a.1) hr)

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

section

variable {l : Fin m → SimplexCategory} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The degeneracy from the algebras of the row at `(0, …, 0)` has a retraction. -/
theorem rowAlgShift_toZero_comp_zeroVertex :
    rowAlgShift k I hπ hdeg (toZero l) ≫ rowAlgShift k I hπ hdeg (zeroVertex l) = 𝟙 _ :=
  (rowAlgShift_comp k I hπ hdeg _ _).trans
    ((congrArg _ (hom_zeroIndex_ext _ _)).trans (rowAlgShift_id k I hπ hdeg _))

include hπ hdeg in
/-- The degeneracy of a composite algebra of the row at `(0, …, 0)` is an algebra of the row `l`. -/
theorem exists_rowValue_eq {c} (hc : DeltaAlg.IsComposite
      (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c) :
    ∃ b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌, rowValue b = degenerate l c := by
  let a : (rowAlg π n k I (zeroIndex m) : SSet.{u}) _⦋0⦌ :=
    ⟨_, (rowAlg_zeroIndex π n k I).ge _ ((homVertexEquiv_mem_compositeAlg_iff _ _ _).2 hc)⟩
  refine ⟨(rowAlgShift k I hπ hdeg (toZero l)).app _ a, ?_⟩
  refine (congrArg (fun φ => (homVertexEquiv _ _).symm (φ.app _ a))
    (rowAlgShift_incl k I hπ hdeg (toZero l))).trans ?_
  refine (homVertexEquiv_symm_map_app _ _).trans ?_
  refine (congrArg (· ≫ _) ((homVertexEquiv_symm_map_app _ _).trans
    (congrArg (· ≫ _) (Equiv.symm_apply_apply _ _)))).trans (Category.assoc _ _ _)

variable {K : SSet.{u}} {v₀ : K _⦋0⦌}
  (hr : IsCompatibleRows (NDelta.{u} 1) π) (hn : 1 ≤ n)
  (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
    IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)

include hr hn hI in
/-- The chains of a composite algebra of strong arrows have values in the row at `(0, …, 0)`. -/
theorem exists_comp_rowAlgShift_eq {χ : (strongAlg π n k I l v₀ : SSet.{u}) ⟶
      (ihom K).obj (rowAlg π n k I l : SSet.{u})}
    (hχ : χ ≫ (ihom K).map (rowMaps π n k I l) = toChains (strongAlg π n k I l v₀)) (v : K _⦋0⦌) :
    ∃ ε, ε ≫ rowAlgShift k I hπ hdeg (toZero l) = χ ≫ evalAt v _ := by
  obtain ⟨ε, hε⟩ :=
    exists_comp_powerMaps_eq_eval (l := l) (k := k) (v₀ := v₀) hπ (hdeg l) hr hn hI v
  refine ⟨ε ≫ Subcomplex.homOfLE (rowAlg_zeroIndex π n k I).ge, ?_⟩
  have : Mono (rowAlgIncl π k I l) := mono_comp _ _
  have e : (χ ≫ evalAt v _) ≫ rowAlgIncl π k I l =
      toChains (strongAlg π n k I l v₀) ≫ evalAt v _ := by
    rw [← hχ, Category.assoc, Category.assoc]
    exact congrArg (χ ≫ ·) (evalAt_naturality v _).symm
  rw [← cancel_mono (rowAlgIncl π k I l), e, Category.assoc, rowAlgShift_incl]
  refine Eq.trans ?_ (toChains_evalVertex (R := strongAlg π n k I l v₀) inf_le_left v).symm
  rw [(ihom (gammaUnder.{u}.obj (op k))).map_comp, comp_whiskerRight,
    (ihom (NDelta.over.{u} I)).map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hε).trans (Category.assoc _ _ _))

include hr hn hI in
/-- A family of chains of maps between algebras with values in the row at `(0, …, 0)` is a family of
composite algebras of strong arrows. -/
theorem exists_hom_strongAlg {T : SSet.{u}} (h : T ⟶ (ihom K).obj (rowAlg π n k I l : SSet.{u}))
    (ε : K _⦋0⦌ → (T ⟶ (rowAlg π n k I (zeroIndex m) : SSet.{u})))
    (hε : ∀ v, ε v ≫ rowAlgShift k I hπ hdeg (toZero l) = h ≫ evalAt v _) :
    ∃ f, f ≫ toChains (strongAlg π n k I l v₀) = h ≫ (ihom K).map (rowMaps π n k I l) ∧
      ∀ v, f ≫ powerMaps (strongAlg π n k I l v₀) ≫ (ihom (NDelta.over.{u} I)).map
        ((ihom (gammaUnder.{u}.obj (op k))).map
          (strongMaps.eval (𝒱.map (toZero l).op) (π.app (op l)) v) ▷ NDelta.{u} n) =
            ε v ≫ rowAlgIncl π k I (zeroIndex m) := by
  have hc (v : K _⦋0⦌) : h ≫ evalAt v _ ≫ rowMaps π n k I l =
      (ε v ≫ Subcomplex.homOfLE (rowAlg_zeroIndex π n k I).le) ≫ powerMaps _ ≫
        (ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map
          (𝒱.map (toZero l).op) ▷ NDelta.{u} n) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hε v)).symm.trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (ε v ≫ ·) (rowAlgShift_incl k I hπ hdeg _))
  obtain ⟨f, hf⟩ := exists_comp_toChains_eq (v₀ := v₀) hπ (hdeg l) hr hn hI
    (MonoidalClosed.uncurry h) (fun v => ε v ≫ Subcomplex.homOfLE (rowAlg_zeroIndex π n k I).le)
    fun v => by
      rw [← hc, ← Category.assoc, ← comp_evalVertex, Category.assoc]
      rfl
  rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry] at hf
  refine ⟨f, hf, fun v => ?_⟩
  have := mono_ihom_map_whiskerRight (A := gammaUnder.{u}.obj (op k)) (O := NDelta.over.{u} I)
    (N := NDelta.{u} n) (𝒱.map (toZero l).op)
  rw [← cancel_mono ((ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map
    (𝒱.map (toZero l).op) ▷ NDelta.{u} n))]
  have e := toChains_evalVertex (R := strongAlg π n k I l v₀) inf_le_left v
  rw [(ihom (gammaUnder.{u}.obj (op k))).map_comp, comp_whiskerRight,
    (ihom (NDelta.over.{u} I)).map_comp] at e
  rw [Category.assoc, Category.assoc, ← e, reassoc_of% hf]
  refine (congrArg (h ≫ ·) (evalAt_naturality v _)).trans ((hc v).trans ?_)
  rw [Category.assoc, Category.assoc]
  rfl

include hπ hdeg in
/-- A composite algebra of strong arrows varies by isomorphisms if its values at the vertices do. -/
theorem range_le_core_of_values {T : SSet.{u}} (f : T ⟶ (strongAlg π n k I l v₀ : SSet.{u}))
    (ε : K _⦋0⦌ → (T ⟶ (rowAlg π n k I (zeroIndex m) : SSet.{u})))
    (hε : ∀ v, f ≫ powerMaps (strongAlg π n k I l v₀) ≫ (ihom (NDelta.over.{u} I)).map
        ((ihom (gammaUnder.{u}.obj (op k))).map
          (strongMaps.eval (𝒱.map (toZero l).op) (π.app (op l)) v) ▷ NDelta.{u} n) =
            ε v ≫ rowAlgIncl π k I (zeroIndex m))
    (hc : ∀ v (e : T _⦋1⦌), IsInvertibleEdge (Edge.mk' ((ε v).app _ e))) :
    Subcomplex.range f ≤ InfinityCat.core (strongAlg π n k I l v₀ : SSet.{u}) := by
  refine range_le_core_of_edges f fun e => ?_
  have hp := map_toZero_comp π l
  refine isInvertibleEdge_of_values (hp ▸ (hπ _).1) (hπ _).1 (hp ▸ hdeg l) v₀ _ fun v => ?_
  refine isInvertibleEdge_of_edge_eq ?_ ((hc v e).map (rowAlgIncl π k I (zeroIndex m)))
  exact congrArg (fun φ => φ.app _ e) (hε v).symm

include hr hn hI in
/-- **The spaces of composite algebras of strong arrows** are the spaces of chains of maps between
algebras, with the isomorphisms whose values at the vertices belong to the row at `(0, …, 0)`. -/
theorem range_core_toChains :
    Subcomplex.range ((InfinityCat.core (strongAlg π n k I l v₀ : SSet.{u})).ι ≫
        toChains (strongAlg π n k I l v₀)) =
      Subcomplex.range ((valuesPart (rowAlgShift k I hπ hdeg (toZero l)) K).ι ≫
        (SSet.core _).ι ≫ (ihom K).map (rowAlgIncl π k I l)) := by
  have hR := fun l => quasicategory_rowAlg (n := n) hπ k I l
  obtain ⟨χ, hχ⟩ := exists_comp_rowMaps_eq_toChains (v₀ := v₀) hπ (hdeg l) hr hn hI
    fun _ => exists_rowValue_eq hπ hdeg
  refine le_antisymm ?_ ?_
  · rintro Δ _ ⟨x, rfl⟩
    have hz : χ.app Δ x.1 ∈ (SSet.core ((ihom K).obj (rowAlg π n k I l : SSet.{u}))).obj Δ := by
      rw [← core_eq_core]
      exact ((InfinityCat.coreMap χ).app Δ x).2
    refine ⟨⟨⟨_, hz⟩, mem_valuesPart.2 fun v => ?_⟩, congrArg (fun φ => φ.app Δ x.1) hχ⟩
    obtain ⟨ε, hε⟩ := exists_comp_rowAlgShift_eq hπ hdeg hr hn hI hχ v
    have ha : ε.app Δ x.1 ∈ (SSet.core (rowAlg π n k I (zeroIndex m) : SSet.{u})).obj Δ := by
      rw [← core_eq_core]
      exact ((InfinityCat.coreMap ε).app Δ x).2
    exact ⟨⟨_, ha⟩, congrArg (fun φ => φ.app Δ x.1) hε⟩
  · let h := (valuesPart (rowAlgShift k I hπ hdeg (toZero l)) K).ι ≫ (SSet.core _).ι
    obtain ⟨f, hf, hv⟩ := exists_hom_strongAlg (v₀ := v₀) hπ hdeg hr hn hI h
      (fun v => (h ≫ evalAt v _) ≫ rowAlgShift k I hπ hdeg (zeroVertex l)) fun v => by
        rw [Category.assoc]
        exact valuesPart_evalAt (rowAlgShift_toZero_comp_zeroVertex hπ hdeg) v
    have hr' := range_le_core_of_values hπ hdeg f _ hv fun v e => ?_
    · rintro Δ _ ⟨x, rfl⟩
      exact ⟨⟨_, hr' _ ⟨x, rfl⟩⟩, congrArg (fun φ => φ.app Δ x) hf⟩
    · refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_mem_core e.1.2).map
        (evalAt v _ ≫ rowAlgShift k I hπ hdeg (zeroVertex l)))
      rfl

end

include hπ hdeg in
/-- **The composite algebras in rows, with strong isomorphisms, are the algebras in the categories
of strong arrows.** -/
theorem isStrongAlgebras_strongPart (hr : IsCompatibleRows (NDelta.{u} 1) π) (hn : 1 ≤ n)
    (hI : ∀ (I : Fin n → SimplexCategory) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I),
      IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
    (h : IsAlgRowsEmbedding π ι) : IsStrongAlgebras π (strongPart.inclusion Y ≫ ι) := by
  intro k K
  obtain ⟨φ, hφ⟩ := exists_iso_core h hπ k K
  have := (h k K).1
  refine ⟨mono_comp (strongPart.level Y k (op K)).ι _, ?_⟩
  refine Eq.trans ?_ (range_core_toChains hπ hdeg hr hn (hI _)).symm
  have hS := fun {Δ : SimplexCategoryᵒᵖ} (y : ((Y.obj k).obj (op K)).obj Δ) =>
    strongPart.mem_level_iff_mem_valuesPart hπ hdeg h φ.hom hφ y
  refine le_antisymm ?_ ?_
  · rintro Δ _ ⟨y, rfl⟩
    exact ⟨⟨_, (hS _).1 y.2⟩, congrArg (fun α => α.app Δ y.1) hφ⟩
  · rintro Δ _ ⟨x, rfl⟩
    have hx : φ.hom.app Δ (φ.inv.app Δ x.1) = x.1 := congrArg (fun α => α.app Δ x.1) φ.inv_hom_id
    refine ⟨⟨φ.inv.app Δ x.1, (hS _).2 (Set.mem_of_eq_of_mem hx x.2)⟩, ?_⟩
    exact (congrArg (fun α => α.app Δ (φ.inv.app Δ x.1)) hφ).symm.trans
      (congrArg (fun z => ((SSet.core _).ι ≫ (ihom _).map (rowAlgIncl π k _ _)).app Δ z) hx)

end ComparisonTheorems.TCPresentation.StrongArrows
