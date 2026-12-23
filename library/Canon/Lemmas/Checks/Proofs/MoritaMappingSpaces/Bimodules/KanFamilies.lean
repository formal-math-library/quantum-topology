import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Families
import Canon.Lemmas.InfinityCat.KanExtension.EquivalentRestriction
import Canon.Lemmas.InfinityCat.KanExtension.FamilyExtension
import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique

/-!
# Left Kan extensions of bimodules

A map to the bimodules between two algebras which is a left Kan extension at every object over the
interval, besides the two ends, is equivalent to every left Kan extension with the same restriction.
A map of two variables which is a left Kan extension at these objects can be changed so that it has
given values at the two ends.

## Main definitions and results

* `Checks.MoritaMapping.intervalEnds`: the two ends of the interval.
* `Checks.MoritaMapping.areNaturallyEquivalentOver_of_isColimitOver_values`
* `Checks.MoritaMapping.exists_given_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat
open InfinityCat.KanExtension (cone chainsIn chainsInIso exists_family_extension_of_isColimitOver
  isInitialOver_restrictOver_of_isColimitOver)

noncomputable section

namespace Checks.MoritaMapping

/-- The two ends of the interval. -/
def intervalEnds : interval.{u}.Subcomplex :=
  ⨆ e : Fin 2, Subcomplex.range (NDelta.endpoint.{u} e)

theorem mem_intervalEnds_iff {d : SimplexCategoryᵒᵖ} {ζ : interval.{u}.obj d} :
    ζ ∈ intervalEnds.obj d ↔ ∃ e x, (NDelta.endpoint.{u} e).app d x = ζ := by
  simp only [intervalEnds, Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

/-- The part of a product over the two ends of the interval. -/
theorem iSup_range_endpoint (T : SSet.{u}) :
    ⨆ e : Fin 2, Subcomplex.range (NDelta.endpoint.{u} e ▷ T) =
      intervalEnds.preimage (fst _ _) := by
  refine le_antisymm (iSup_le fun e => ?_) fun d x hx => ?_
  · rintro d _ ⟨y, rfl⟩
    exact mem_intervalEnds_iff.2 ⟨e, y.1, rfl⟩
  · obtain ⟨e, y, hy⟩ := mem_intervalEnds_iff.1 hx
    exact le_iSup (fun e : Fin 2 => Subcomplex.range (NDelta.endpoint.{u} e ▷ T)) e d
      ⟨(y, x.2), Prod.ext hy rfl⟩

theorem mem_familyBoundary_iff {T : SSet.{u}} {R : T.Subcomplex} {d : SimplexCategoryᵒᵖ}
    {x : (interval.{u} ⊗ T).obj d} :
    x ∈ (familyBoundary R).obj d ↔ x.2 ∈ R.obj d ∨ x.1 ∈ intervalEnds.obj d := by
  rw [familyBoundary, iSup_range_endpoint]
  rfl

/-- A simplex whose first vertex lies at an end of the interval lies at that end. -/
theorem mem_intervalEnds_of_first {n : ℕ} {b : interval.{u} _⦋n⦌}
    (h : interval.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b ∈ intervalEnds.obj _) :
    b ∈ intervalEnds.obj _ := by
  obtain ⟨i, x, h⟩ := mem_intervalEnds_iff.1 h
  let c : ComposableArrows (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ n := b
  let E := (DeltaN.endpointFunctor.{u} i).op
  have h₀ : E.obj (x.obj 0) = c.obj 0 := Functor.congr_obj h 0
  have hobj (j : Fin (n + 1)) : E.obj (op (c.obj j).unop.left) = c.obj j := by
    have key {X Y : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)} (f : Y ⟶ X)
        (hX : E.obj (x.obj 0) = op X) : E.obj (op Y.left) = op Y := by
      obtain rfl : (E.obj (x.obj 0)).unop = X := congrArg unop hX
      obtain ⟨T, g, rfl⟩ := Over.mk_surjective Y
      exact congrArg (fun φ => op (Over.mk φ)) (Over.w f)
    exact key (c.map (homOfLE (Fin.zero_le j))).unop h₀
  have hext (F : ComposableArrows (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ n)
      (hF : ∀ j, F.obj j = c.obj j)
      (h : F ⋙ (Over.forget _).op = c ⋙ (Over.forget _).op) : F = c :=
    CategoryTheory.Functor.ext hF fun j k f => (Over.forget _).op.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h f)
  exact mem_intervalEnds_iff.2 ⟨i, (NDelta.overProj _).app _ b, hext _ hobj rfl⟩

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {Q : Type u} [Category.{0} Q] (Y : ObjectProperty Q)

/-- A map to the bimodules which is a left Kan extension at the objects over the interval, besides
the ends, is initial over its restriction. -/
theorem isInitialOver_restrictOver_deltaBimodules [InnerFibration p] (hA : A ≫ p = 𝟙 _)
    (hB : B ≫ p = 𝟙 _) {g : nerve Q ⟶ (deltaBimodules p A B : SSet.{u})}
    (hg : ∀ ζ : interval.{u} _⦋0⦌, ζ ∉ intervalEnds.obj _ → ∀ b, ¬ Y b → NerveCone.IsColimitOver p
      (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ lift (SSet.const ζ) (𝟙 _) ≫ family g)) :
    IsInitialOver (restrictOver (chainsIn fun b : Qᵒᵖ => Y b.unop).ι (deltaBimodules.proj p A B))
      (homVertexEquiv _ _ g) := by
  refine isInitialOver_restrictOver fun k v P R hP hR hPR hPg => ?_
  let M := interval.{u}
  let N := nerve Q
  let E := intervalEnds.{u}
  let K := chainsIn fun b : Qᵒᵖ => Y b.unop
  let D : (Δ[k + 1] : SSet.{u}).Subcomplex := ∂Δ[k + 1]
  have hD : ∀ s : (Δ[k + 1] : SSet.{u}) _⦋0⦌, s ∈ D.obj _ := fun s => by
    rw [boundary_obj_eq_univ 0 (k + 1) (Nat.succ_pos k)]
    exact Set.mem_univ _
  have hpush := Subcomplex.unionProd.isPushout K D
  -- it suffices to extend a map of two variables
  obtain ⟨G, hG, hGR, -, hext⟩ := exists_extension_of_family hA hB (K.unionProd D)
    (hpush.desc P R hPR) v
    (hpush.hom_ext (by rw [hpush.inl_desc_assoc, hP]; rfl) (by rw [hpush.inr_desc_assoc, hR]; rfl))
  let e : (M ⊗ Δ[k + 1]) ⊗ N ≅ M ⊗ (N ⊗ Δ[k + 1]) := α_ _ _ _ ≪≫ whiskerLeftIso M (β_ _ _)
  have h₁ : Subcomplex.range ((E.unionProd D).ι ▷ N ≫ e.hom) ≤
      familyBoundary (K.unionProd D) := by
    rintro d _ ⟨⟨z, x⟩, rfl⟩
    exact mem_familyBoundary_iff.2 (((Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2).imp_left
      fun h => (Subcomplex.mem_unionProd_iff _ _ (x, z.1.2)).2 (Or.inl h))
  have h₂ : Subcomplex.range ((M ⊗ Δ[k + 1]) ◁ K.ι ≫ e.hom) ≤
      familyBoundary (K.unionProd D) := by
    rintro d _ ⟨⟨z, x⟩, rfl⟩
    exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ (x.1, z.2)).2 (Or.inr x.2))
  have hU : ∀ b : (M ⊗ Δ[k + 1] : SSet.{u}) _⦋0⦌, b ∈ (E.unionProd D).obj _ := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ b).2 (Or.inl (hD _))
  -- the value at the first vertex of a simplex is a value of `g`
  have h₃ : ∀ (n : ℕ) (b : (M ⊗ Δ[k + 1] : SSet.{u}) _⦋n + 1⦌), b.2 ∉ D.obj _ →
      lift (SSet.const (Y := (E.unionProd D : SSet.{u}))
        ⟨(M ⊗ Δ[k + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hU _⟩)
          (𝟙 N) ≫ Subcomplex.lift _ h₁ ≫ G =
      lift (SSet.const (M.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.1)) (𝟙 _) ≫
        family g := fun n b hb => by
    have hb₂ : (Δ[k + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.2 =
        (boundaryVertex k 0).1 := by
      obtain ⟨i, hi⟩ := not_not.1 hb 0
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      exact le_antisymm ((SSet.stdSimplex.monotone_apply b.2 (Fin.zero_le i)).trans_eq hi)
        (Fin.zero_le _)
    have hgP : family g = M ◁ lift (𝟙 N) (SSet.const (boundaryVertex k 0)) ≫
        M ◁ Subcomplex.unionProd.ι₁ K D ≫ family (hpush.desc P R hPR) := by
      rw [← family_precomp, hpush.inl_desc, ← family_precomp, hPg]
    rw [hgP]
    ext d z
    refine Eq.trans ?_ (hGR d (M.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (M.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.1), (z,
        (Δ[k + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (boundaryVertex k 0).1)) ((Subcomplex.mem_unionProd_iff _ _ _).2
            (Or.inl (D.map _ (boundaryVertex k 0).2))))
    exact congrArg (G.app d) (Subtype.ext (Prod.ext rfl (Prod.ext rfl (congrArg
      ((Δ[k + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op) hb₂))))
  obtain ⟨F, hF, hFK, hFp⟩ := exists_family_extension_of_isColimitOver Y (q := p)
    (E.unionProd D) hU (e.hom ≫ M ◁ v ≫ intervalBase.{u} m)
    (Subcomplex.lift _ h₁ ≫ G) (Subcomplex.lift _ h₂ ≫ G) (by rw [Category.assoc, hG]; rfl)
    (by rw [Category.assoc, hG]; rfl) rfl fun n b _ hb x hx => by
      have hb' := not_or.1 fun h => hb ((Subcomplex.mem_unionProd_iff _ _ b).2 h)
      rw [h₃ n b hb'.1]
      exact hg _ (fun h => hb'.2 (mem_intervalEnds_of_first h)) x hx
  obtain ⟨f, -, hf, hfv⟩ := hext (e.inv ≫ F) (by
    ext d ⟨⟨ζ, x, s⟩, h⟩
    have h' : (ζ, s) ∈ (E.unionProd D).obj d ∨ x ∈ K.obj d :=
      (mem_familyBoundary_iff.1 h).elim
        (fun h => ((Subcomplex.mem_unionProd_iff _ _ (x, s)).1 h).imp_left fun h =>
          (Subcomplex.mem_unionProd_iff _ _ (ζ, s)).2 (Or.inl h))
        fun h => Or.inl ((Subcomplex.mem_unionProd_iff _ _ (ζ, s)).2 (Or.inr h))
    obtain h' | h' := h'
    · exact congrArg (fun φ => φ.app d (⟨(ζ, s), h'⟩, x)) hF
    · exact congrArg (fun φ => φ.app d ((ζ, s), ⟨x, h'⟩)) hFK)
    (by rw [Category.assoc, hFp, Iso.inv_hom_id_assoc])
    fun i t ht => absurd ((Subcomplex.mem_unionProd_iff _ _ t).2 (Or.inl (hD _))) ht
  refine ⟨f, ?_, ?_, hfv⟩
  · rw [← hpush.inl_desc P R hPR, ← hf]
    rfl
  · rw [← hpush.inr_desc P R hPR, ← hf]
    rfl

/-- **Left Kan extensions of bimodules are computed at the objects over the interval.**  A map to
the bimodules which is a left Kan extension at these objects, besides the ends, is equivalent to
every left Kan extension with the same restriction. -/
theorem areNaturallyEquivalentOver_of_isColimitOver_values [InnerFibration p]
    [InnerFibration (deltaBimodules.proj p A B)] (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    {g g' : nerve Q ⟶ (deltaBimodules p A B : SSet.{u})}
    (h : g ≫ deltaBimodules.proj p A B = g' ≫ deltaBimodules.proj p A B)
    (hY : nerveMap Y.ι ≫ g = nerveMap Y.ι ≫ g')
    (hg : ∀ ζ : interval.{u} _⦋0⦌, ζ ∉ intervalEnds.obj _ → ∀ b, ¬ Y b → NerveCone.IsColimitOver p
      (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ lift (SSet.const ζ) (𝟙 _) ≫ family g))
    (hg' : ∀ b, ¬ Y b → NerveCone.IsColimitOver (deltaBimodules.proj p A B)
      (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ g')) :
    AreNaturallyEquivalentOver (deltaBimodules.proj p A B) g g' := by
  have : Quasicategory (NDelta.{u} m) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (deltaBimodules.proj p A B)
  exact areNaturallyEquivalentOver_of_isInitialOver (congrArg ((chainsInIso Y).hom ≫ ·) hY) h
    (isInitialOver_restrictOver_deltaBimodules Y hA hB hg)
    (isInitialOver_restrictOver_of_isColimitOver Y hg')

variable {Y} in
/-- A map of two variables which is a left Kan extension at the objects over the interval, besides
the ends, can be changed to given values at the ends, without change on the restriction and outside
the ends. -/
theorem exists_given_ends [InnerFibration p] (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    (v : nerve Q ⟶ NDelta.{u} m) (F : interval.{u} ⊗ nerve Q ⟶ C)
    (hF : F ≫ p = interval.{u} ◁ v ≫ intervalBase.{u} m)
    (hends : ∀ e : Fin 2, NDelta.endpoint.{u} e ▷ _ ≫ interval.{u} ◁ nerveMap Y.ι ≫ F =
      NDelta.{u} 1 ◁ (nerveMap Y.ι ≫ v) ≫ inv (NDelta.split.{u} m) ≫ ![A, B] e)
    (hcolim : ∀ ζ : interval.{u} _⦋0⦌, ζ ∉ intervalEnds.obj _ → ∀ b, ¬ Y b →
      NerveCone.IsColimitOver p
        (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ lift (SSet.const ζ) (𝟙 _) ≫ F)) :
    ∃ F' : interval.{u} ⊗ nerve Q ⟶ C, F' ≫ p = interval.{u} ◁ v ≫ intervalBase.{u} m ∧
      interval.{u} ◁ nerveMap Y.ι ≫ F' = interval.{u} ◁ nerveMap Y.ι ≫ F ∧
      (∀ e : Fin 2, NDelta.endpoint.{u} e ▷ _ ≫ F' =
        NDelta.{u} 1 ◁ v ≫ inv (NDelta.split.{u} m) ≫ ![A, B] e) ∧
      (InfinityCat.fullSubcomplex _ {ζ | ζ ∉ intervalEnds.{u}.obj _}).ι ▷ _ ≫ F' =
        (InfinityCat.fullSubcomplex _ _).ι ▷ _ ≫ F := by
  let M := interval.{u}
  let N := nerve Q
  let Z := InfinityCat.fullSubcomplex M {ζ | ζ ∉ intervalEnds.{u}.obj _}
  let K := chainsIn fun b : Qᵒᵖ => Y b.unop
  have hAB : ∀ e : Fin 2, ![A, B] e ≫ p = 𝟙 _ := fun e => by
    fin_cases e
    exacts [hA, hB]
  obtain ⟨G, hG, hGe, hGp⟩ := exists_glue_family (Z.preimage (fst M N))
    (fun e : Fin 2 => NDelta.endpoint.{u} e ▷ N) ((Z.preimage (fst M N)).ι ≫ F)
    (fun e => NDelta.{u} 1 ◁ v ≫ inv (NDelta.split.{u} m) ≫ ![A, B] e) p
    (M ◁ v ≫ intervalBase.{u} m) (by rw [Category.assoc, hF])
    (fun e => by
      rw [Category.assoc, Category.assoc, hAB, Category.comp_id, intervalBase,
        ← whisker_exchange_assoc]
      rfl)
    (fun e d x hx => absurd (intervalEnds.map _ (mem_intervalEnds_iff.2 ⟨e, x.1, rfl⟩))
      (hx (SimplexCategory.const ⦋0⦌ d.unop 0)))
    (fun e e' d x x' _ h => by
      have h' : ((NDelta.endpoint.{u} e).app d x.1, x.2) =
        ((NDelta.endpoint.{u} e').app d x'.1, x'.2) := h
      obtain ⟨rfl, h₁⟩ := endpoint_app_inj (Prod.mk.inj h').1
      exact congrArg (Sigma.mk e) (Prod.ext h₁ (Prod.mk.inj h').2))
  let U : M.Subcomplex := Z ⊔ intervalEnds.{u}
  have hU : ∀ b : M _⦋0⦌, b ∈ U.obj _ := fun b =>
    (em (b ∈ intervalEnds.{u}.obj _)).symm.imp_left (vertex_mem_fullSubcomplex_iff _).2
  have h₁ : Subcomplex.range (U.ι ▷ N) ≤
      Z.preimage (fst M N) ⊔ ⨆ e : Fin 2, Subcomplex.range (NDelta.endpoint.{u} e ▷ N) := by
    rw [iSup_range_endpoint]
    rintro d _ ⟨⟨b, x⟩, rfl⟩
    exact b.2
  obtain ⟨F', hF', hF'K, hF'p⟩ := exists_family_extension_of_isColimitOver Y
    (q := p) U hU (M ◁ v ≫ intervalBase.{u} m) (Subcomplex.lift _ h₁ ≫ G) (M ◁ K.ι ≫ F)
    (by rw [Category.assoc, hGp]; rfl) (by rw [Category.assoc, hF]) (by
      ext d ⟨⟨b, hb⟩, y⟩
      obtain hb | hb := id hb
      · exact congrArg (fun φ => φ.app d ⟨(b, y.1), hb⟩) hG
      · obtain ⟨e, x, rfl⟩ := mem_intervalEnds_iff.1 hb
        exact (congrArg (fun φ => φ.app d (x, y.1)) (hGe e)).trans (congrArg
          (fun φ => φ.app d (x, (chainsInIso Y).hom.app d y)) (hends e)).symm)
    fun n b _ hb x hx => by
      let ζ := M.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b
      have hζ : ζ ∉ intervalEnds.obj _ := fun h => hb (Or.inr (mem_intervalEnds_of_first h))
      convert hcolim ζ hζ x hx using 2
      ext d z
      exact congrArg (fun φ => φ.app d ⟨(M.map (SimplexCategory.const d.unop ⦋0⦌ 0).op ζ, z),
        Z.map _ ((vertex_mem_fullSubcomplex_iff _).2 hζ)⟩) hG
  refine ⟨F', hF'p, congrArg (M ◁ (chainsInIso Y).inv ≫ ·) hF'K, fun e => ?_, ?_⟩
  · rw [← hGe e]
    ext d ⟨y, x⟩
    exact congrArg (fun φ => φ.app d (⟨(NDelta.endpoint.{u} e).app d y,
      Or.inr (mem_intervalEnds_iff.2 ⟨e, y, rfl⟩)⟩, x)) hF'
  · ext d ⟨b, x⟩
    exact (congrArg (fun φ => φ.app d (⟨b.1, Or.inl b.2⟩, x)) hF').trans
      (congrArg (fun φ => φ.app d ⟨(b.1, x), b.2⟩) hG)

end Checks.MoritaMapping

end
