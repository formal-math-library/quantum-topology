import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.KanFamilies
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Cones of bimodules as families of cones

A cone on a diagram of bimodules between two algebras has a value at every object over the interval,
a cone in the infinity-category that contains the bimodules.  At the two ends of the interval this
value is constant.

## Main definitions and results

* `Checks.MoritaMapping.diagramFamily`, `Checks.MoritaMapping.coneFamily`: the values of a family of
  diagrams and of a family of cones.
* `Checks.MoritaMapping.constantCones`: the constant cones.
* `Checks.MoritaMapping.exists_coneFamily_eq`: which maps are the values of a family of cones.
* `Checks.MoritaMapping.isInitialOver_toDiagrams_proj`: relative colimits of bimodules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

open relativeCones relativeDiagrams

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {L T T' : SSet.{u}}

/-- The exchange of the first two factors of a product. -/
abbrev leftSwap (L M T : SSet.{u}) : L ⊗ (M ⊗ T) ⟶ M ⊗ (L ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

theorem exists_diagramFamily (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) :
    ∃ D : interval.{u} ⊗ T ⟶ relativeDiagrams p L,
      diagram D = leftSwap _ _ _ ≫ family (diagram d) ∧
        relativeDiagrams.base D =
          interval.{u} ◁ relativeDiagrams.base d ≫ intervalBase.{u} m :=
  relativeDiagrams.exists_hom _ _ (by
    rw [Category.assoc, family_comp, diagram_comp]
    rfl)

/-- The values of a family of diagrams of bimodules at the objects over the interval. -/
def diagramFamily (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) :
    interval.{u} ⊗ T ⟶ relativeDiagrams p L :=
  (exists_diagramFamily d).choose

theorem diagram_diagramFamily (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) :
    diagram (diagramFamily d) = leftSwap _ _ _ ≫ family (diagram d) :=
  (exists_diagramFamily d).choose_spec.1

theorem base_diagramFamily (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) :
    relativeDiagrams.base (diagramFamily d) =
      interval.{u} ◁ relativeDiagrams.base d ≫ intervalBase.{u} m :=
  (exists_diagramFamily d).choose_spec.2

theorem exists_coneFamily (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) :
    ∃ F : interval.{u} ⊗ T ⟶ relativeCones p L,
      cone F = familyShuffle L _ T ≫ family (cone c) ∧ apex F = family (apex c) :=
  relativeCones.exists_hom _ _
    (by
      have h := congrArg family (ι₁_cone c)
      rw [family_precomp, family_precomp] at h
      ext d ⟨l, x, t⟩
      exact congrArg (fun φ : interval.{u} ⊗ (L ⊗ T) ⟶ C => φ.app d (x, (l, t))) h)
    (by
      rw [Category.assoc, family_comp, family_comp, cone_comp]
      rfl)

/-- The values of a family of cones of bimodules at the objects over the interval. -/
def coneFamily (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) :
    interval.{u} ⊗ T ⟶ relativeCones p L :=
  (exists_coneFamily c).choose

theorem cone_coneFamily (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) :
    cone (coneFamily c) = familyShuffle L _ T ≫ family (cone c) :=
  (exists_coneFamily c).choose_spec.1

theorem apex_coneFamily (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) :
    apex (coneFamily c) = family (apex c) :=
  (exists_coneFamily c).choose_spec.2

theorem diagramFamily_precomp (h : T' ⟶ T)
    (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) :
    diagramFamily (h ≫ d) = interval.{u} ◁ h ≫ diagramFamily d := by
  refine relativeDiagrams.hom_ext ?_ ?_
  · rw [diagram_natural, diagram_diagramFamily, diagram_diagramFamily, diagram_natural,
      family_precomp]
    rfl
  · rw [base_diagramFamily]
    refine Eq.trans ?_ ((congrArg (interval.{u} ◁ h ≫ ·) (base_diagramFamily d)).symm.trans
      (Category.assoc _ _ _).symm)
    rfl

theorem coneFamily_precomp (h : T' ⟶ T) (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) :
    coneFamily (h ≫ c) = interval.{u} ◁ h ≫ coneFamily c := by
  refine relativeCones.hom_ext ?_ ?_
  · rw [cone_natural, cone_coneFamily, cone_coneFamily, cone_natural, family_precomp]
    rfl
  · rw [apex_coneFamily, apex, Category.assoc, family_precomp]
    exact congrArg (interval.{u} ◁ h ≫ ·) (apex_coneFamily c).symm

/-- The values of a cone lie over those of its diagram. -/
theorem coneFamily_comp_toDiagrams (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) :
    coneFamily c ≫ toDiagrams p L = diagramFamily (c ≫ toDiagrams _ L) := by
  refine relativeDiagrams.hom_ext ?_ ?_
  · rw [diagram_comp_toDiagrams, cone_coneFamily, diagram_diagramFamily, diagram_comp_toDiagrams,
      family_precomp]
    rfl
  · rw [base_comp_toDiagrams, apex_coneFamily, base_diagramFamily, base_comp_toDiagrams,
      family_comp]

theorem exists_constantCones {X S : SSet.{u}} (q : X ⟶ S) (L : SSet.{u}) :
    ∃ c : X ⟶ relativeCones q L, cone c = fst _ _ ≫ snd L X ∧ apex c = 𝟙 X :=
  relativeCones.exists_hom _ _ (by ext d ⟨l, x⟩; rfl)
    (by simp only [Category.assoc, Category.id_comp])

/-- The constant cones. -/
def constantCones {X S : SSet.{u}} (q : X ⟶ S) (L : SSet.{u}) : X ⟶ relativeCones q L :=
  (exists_constantCones q L).choose

theorem cone_comp_constantCones {X S : SSet.{u}} (q : X ⟶ S) (x : T ⟶ X) :
    cone (x ≫ constantCones q L) = fst _ _ ≫ snd L T ≫ x := by
  rw [cone_natural, constantCones, (exists_constantCones q L).choose_spec.1]
  rfl

theorem apex_comp_constantCones {X S : SSet.{u}} (q : X ⟶ S) (x : T ⟶ X) :
    apex (x ≫ constantCones q L) = x := by
  rw [apex, Category.assoc]
  exact (congrArg (x ≫ ·) (exists_constantCones q L).choose_spec.2).trans (Category.comp_id x)

/-- A family over an end of the interval. -/
abbrev endFamily (A B : NDelta.{u} (m + 1) ⟶ C) (τ : T ⟶ NDelta.{u} m) (v : Fin 2) :
    NDelta.{u} 1 ⊗ T ⟶ C :=
  NDelta.{u} 1 ◁ τ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v

/-- At the ends of the interval the values of cones are constant. -/
theorem endpoint_coneFamily (c : T ⟶ relativeCones (deltaBimodules.proj p A B) L) (v : Fin 2) :
    NDelta.endpoint.{u} v ▷ T ≫ coneFamily c =
      endFamily A B (apex c ≫ deltaBimodules.proj p A B) v ≫ constantCones p L := by
  refine relativeCones.hom_ext ?_ ?_
  · have h := endpoint_family (cone c) v
    rw [cone_comp] at h
    rw [cone_natural, cone_coneFamily, cone_comp_constantCones]
    ext d ⟨⟨l, x, t⟩, s⟩
    exact congrArg (fun φ : NDelta.{u} 1 ⊗ ((L ⊗ T) ⊗ Δ[1]) ⟶ C => φ.app d (x, ((l, t), s))) h
  · rw [apex_comp_constantCones, apex, Category.assoc]
    exact (congrArg (NDelta.endpoint.{u} v ▷ T ≫ ·) (apex_coneFamily c)).trans
      (endpoint_family (apex c) v)

/-- At the ends of the interval the values of diagrams are constant. -/
theorem endpoint_diagramFamily (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) (v : Fin 2) :
    NDelta.endpoint.{u} v ▷ T ≫ diagramFamily d =
      endFamily A B (relativeDiagrams.base d) v ≫ constantCones p L ≫ toDiagrams p L := by
  have hAB : ![A, B] v ≫ p = 𝟙 _ := by
    fin_cases v
    exacts [hA, hB]
  refine relativeDiagrams.hom_ext ?_ ?_
  · have h := endpoint_family (diagram d) v
    rw [diagram_comp] at h
    rw [diagram_natural, diagram_diagramFamily, ← Category.assoc (endFamily A B _ v),
      diagram_comp_toDiagrams, cone_comp_constantCones]
    ext d ⟨l, x, t⟩
    exact congrArg (fun φ : NDelta.{u} 1 ⊗ (L ⊗ T) ⟶ C => φ.app d (x, (l, t))) h
  · rw [← Category.assoc (endFamily A B _ v), base_comp_toDiagrams, apex_comp_constantCones,
      relativeDiagrams.base, Category.assoc]
    refine (congrArg (NDelta.endpoint.{u} v ▷ T ≫ ·) (base_diagramFamily d)).trans ?_
    rw [Category.assoc, Category.assoc, hAB, Category.comp_id, intervalBase,
      ← whisker_exchange_assoc]
    rfl

/-- A family of cones with the two algebras at the ends of the interval, over the values of a family
of diagrams of bimodules, whose apexes are bimodules, is a family of cones of bimodules. -/
theorem exists_coneFamily_eq (F : interval.{u} ⊗ T ⟶ relativeCones p L)
    (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L)
    (hF : F ≫ toDiagrams p L = diagramFamily d)
    (hv : ∀ v : Fin 2, NDelta.endpoint.{u} v ▷ T ≫ F =
      endFamily A B (relativeDiagrams.base d) v ≫ constantCones p L)
    (he : ∀ (e : interval.{u} _⦋1⦌) (t : T _⦋0⦌),
      NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e) →
        IsCoCartesianEdge p ((apex F).app _ (e, T.σ 0 t))) :
    ∃ c : T ⟶ relativeCones (deltaBimodules.proj p A B) L,
      coneFamily c = F ∧ c ≫ toDiagrams _ L = d := by
  have hFp : apex F ≫ p = interval.{u} ◁ relativeDiagrams.base d ≫ intervalBase.{u} m := by
    rw [← base_comp_toDiagrams, hF, base_diagramFamily]
  have hF₀ : ι₀ ≫ cone F = leftSwap _ _ _ ≫ family (diagram d) := by
    rw [← diagram_comp_toDiagrams, hF, diagram_diagramFamily]
  obtain ⟨a, ha, had⟩ := exists_family (A := A) (B := B) (apex F) (relativeDiagrams.base d) hFp
    (fun v => by
      refine Eq.trans ?_ (apex_comp_constantCones (L := L) p (endFamily A B _ v))
      rw [← hv, apex, apex, Category.assoc]) he
  let φ : interval.{u} ⊗ ((L ⊗ T) ⊗ Δ[1]) ⟶ (L ⊗ (interval.{u} ⊗ T)) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _ ≫ snd _ _)
  obtain ⟨g, hg, hgd⟩ := exists_family (A := A) (B := B) (p := p) (φ ≫ cone F)
    (fst _ _ ≫ snd L T ≫ relativeDiagrams.base d)
    (by rw [Category.assoc, cone_comp, hFp]; rfl)
    (fun v => by
      have h := congrArg cone (hv v)
      rw [cone_natural, cone_comp_constantCones] at h
      ext d ⟨x, ⟨l, t⟩, s⟩
      exact congrArg (fun φ : (L ⊗ (NDelta.{u} 1 ⊗ T)) ⊗ Δ[1] ⟶ C => φ.app d ((l, (x, t)), s)) h)
    (by
      rintro e ⟨⟨l, t⟩, s⟩ hi
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      fin_cases i
      · refine (congrArg (IsCoCartesianEdge p) (Eq.trans ?_ (congrArg
          (fun φ : L ⊗ (interval.{u} ⊗ T) ⟶ C => φ.app _ (L.σ 0 l, (e, T.σ 0 t))) hF₀))).mpr
          (isCoCartesianEdge_family (diagram d) hi (l, t))
        exact congrArg (fun s => (cone F).app _ ((L.σ 0 l, (e, T.σ 0 t)), s))
          (SSet.stdSimplex.ext _ _ fun _ => rfl)
      · refine (congrArg (IsCoCartesianEdge p) (Eq.trans ?_ (congrArg
          (fun φ : L ⊗ (interval.{u} ⊗ T) ⟶ C => φ.app _ (L.σ 0 l, (e, T.σ 0 t)))
            (ι₁_cone F)))).mpr (he e t hi)
        exact congrArg (fun s => (cone F).app _ ((L.σ 0 l, (e, T.σ 0 t)), s))
          (SSet.stdSimplex.ext _ _ fun _ => rfl))
  obtain ⟨c, hc, hca⟩ := relativeCones.exists_hom (p := deltaBimodules.proj p A B) g a
    (hom_deltaBimodules_ext (by
      rw [family_precomp, family_precomp, hg, ha]
      ext d ⟨x, l, t⟩
      exact congrArg (fun φ : L ⊗ (interval.{u} ⊗ T) ⟶ C => φ.app d (l, (x, t))) (ι₁_cone F))
      (by rw [Category.assoc, hgd, Category.assoc, had]; rfl))
    (by rw [hgd, had])
  refine ⟨c, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext
    (hom_deltaBimodules_ext ?_ ?_) ?_⟩
  · rw [cone_coneFamily, hc, hg]
    rfl
  · rw [apex_coneFamily, hca, ha]
  · rw [diagram_comp_toDiagrams, hc, family_precomp, hg]
    ext d ⟨x, l, t⟩
    exact congrArg (fun φ : L ⊗ (interval.{u} ⊗ T) ⟶ C => φ.app d (l, (x, t))) hF₀
  · rw [diagram_comp_toDiagrams, hc, Category.assoc, hgd, diagram_comp]
    rfl
  · rw [base_comp_toDiagrams, hca, had]

/-- Families of cones of bimodules are determined by their values. -/
theorem coneFamily_ext {c c' : T ⟶ relativeCones (deltaBimodules.proj p A B) L}
    (h : coneFamily c = coneFamily c') (h' : c ≫ toDiagrams _ L = c' ≫ toDiagrams _ L) :
    c = c' := by
  have hb := congrArg relativeDiagrams.base h'
  rw [base_comp_toDiagrams, base_comp_toDiagrams] at hb
  refine relativeCones.hom_ext (hom_deltaBimodules_ext ?_ ?_) (hom_deltaBimodules_ext ?_ hb)
  · have h₁ := congrArg cone h
    rw [cone_coneFamily, cone_coneFamily] at h₁
    ext d ⟨x, ⟨l, t⟩, s⟩
    exact congrArg (fun φ : (L ⊗ (interval.{u} ⊗ T)) ⊗ Δ[1] ⟶ C => φ.app d ((l, (x, t)), s)) h₁
  · rw [cone_comp, cone_comp, hb]
  · rw [← apex_coneFamily, ← apex_coneFamily, h]

/-- **Extending the values of cones of bimodules.**  A map of two variables to the cones, which is
given on a simplicial subset `V` and constant at the ends of the interval, extends over the values
of a family of diagrams, if the first vertices of the simplices that are missing go to cones initial
over their diagrams. -/
theorem exists_extension_of_isInitialOver (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    (d : T ⟶ relativeDiagrams (deltaBimodules.proj p A B) L) (V : (interval.{u} ⊗ T).Subcomplex)
    (f : (V : SSet.{u}) ⟶ relativeCones p L)
    (hf : f ≫ toDiagrams p L = V.ι ≫ diagramFamily d)
    (hfv : ∀ (v : Fin 2) (k : SimplexCategoryᵒᵖ) (x : (NDelta.{u} 1 ⊗ T).obj k)
      (hx : (NDelta.endpoint.{u} v ▷ T).app k x ∈ V.obj k), f.app k ⟨_, hx⟩ =
        (endFamily A B (relativeDiagrams.base d) v ≫ constantCones p L).app k x)
    (hV : ∀ b : (interval.{u} ⊗ T) _⦋0⦌, b.1 ∉ intervalEnds.{u}.obj _ → b ∈ V.obj _)
    (hi : ∀ (n : ℕ) (b : (interval.{u} ⊗ T : SSet.{u}) _⦋n + 1⦌), b ∉ V.obj _ →
      interval.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.1 ∉ intervalEnds.obj _ →
      ∀ h : (interval.{u} ⊗ T : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b ∈ V.obj _,
        IsInitialOver (toDiagrams p L) (f.app _ ⟨_, h⟩)) :
    ∃ F : interval.{u} ⊗ T ⟶ relativeCones p L, V.ι ≫ F = f ∧
      F ≫ toDiagrams p L = diagramFamily d ∧ ∀ v : Fin 2, NDelta.endpoint.{u} v ▷ T ≫ F =
        endFamily A B (relativeDiagrams.base d) v ≫ constantCones p L := by
  obtain ⟨G, hG, hGv, hGp⟩ := exists_glue_family V (fun v : Fin 2 => NDelta.endpoint.{u} v ▷ T) f
    (fun v => endFamily A B (relativeDiagrams.base d) v ≫ constantCones p L) (toDiagrams p L)
    (diagramFamily d) hf
    (fun v => by rw [Category.assoc, endpoint_diagramFamily hA hB])
    (fun v k x hx => (hfv v k x hx).symm)
    (fun v v' k x x' _ h => by
      have h' : ((NDelta.endpoint.{u} v).app k x.1, x.2) =
        ((NDelta.endpoint.{u} v').app k x'.1, x'.2) := h
      obtain ⟨rfl, h₁⟩ := endpoint_app_inj (Prod.mk.inj h').1
      exact congrArg (Sigma.mk v) (Prod.ext h₁ (Prod.mk.inj h').2))
  have hends := iSup_range_endpoint.{u} T
  obtain ⟨F, hF, hFp⟩ := IsInitialOver.exists_extension _ (fun b => by
      by_cases hb : b.1 ∈ intervalEnds.{u}.obj _
      · exact Or.inr (hends.ge _ hb)
      · exact Or.inl (hV b hb)) G (diagramFamily d) hGp fun n b _ hb => by
    have hb' := not_or.1 hb
    have hb₁ : interval.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.1 ∉
        intervalEnds.obj _ := fun h => hb'.2 (hends.ge _ (mem_intervalEnds_of_first h))
    convert hi n b hb'.1 hb₁ (hV _ hb₁) using 1
    exact congrArg (fun φ : (V : SSet.{u}) ⟶ _ => φ.app _ ⟨_, hV _ hb₁⟩) hG
  refine ⟨F, ?_, hFp, fun v => ?_⟩
  · rw [← hG, ← hF]
    rfl
  · rw [← hGv, ← hF]
    rfl

/-- **Relative colimits of bimodules are computed at the objects over the interval.**  A cone of
bimodules is initial over its diagram if its values at the objects over the interval, besides the
ends, are. -/
theorem isInitialOver_toDiagrams_proj (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _)
    (z : (relativeCones (deltaBimodules.proj p A B) L) _⦋0⦌)
    (hz : ∀ ζ : interval.{u} _⦋0⦌, ζ ∉ intervalEnds.obj _ →
      IsInitialOver (toDiagrams p L) ((coneFamily (𝟙 _)).app _ (ζ, z))) :
    IsInitialOver (toDiagrams (deltaBimodules.proj p A B) L) z := by
  intro n σ τ hστ hσ
  let Y : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let V : (interval.{u} ⊗ Δ[n + 1]).Subcomplex := Y.preimage (snd _ _)
  have hY : ∀ t : (Δ[n + 1] : SSet.{u}) _⦋0⦌, t ∈ Y.obj _ := fun t => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ t
  let j : (V : SSet.{u}) ⟶ interval.{u} ⊗ (Y : SSet.{u}) :=
    lift (V.ι ≫ fst _ _) (Y.fromPreimage (snd _ _))
  have hbase : apex σ ≫ deltaBimodules.proj p A B = Y.ι ≫ relativeDiagrams.base τ := by
    rw [← base_comp_toDiagrams, hστ, relativeDiagrams.base, Category.assoc]
  obtain ⟨F, hF, hFp, hFv⟩ := exists_extension_of_isInitialOver hA hB τ V (j ≫ coneFamily σ)
    (by rw [Category.assoc, coneFamily_comp_toDiagrams, hστ, diagramFamily_precomp]; rfl)
    (fun v k x hx => by
      have h := endpoint_coneFamily σ v
      rw [hbase] at h
      exact congrArg (fun φ : NDelta.{u} 1 ⊗ (Y : SSet.{u}) ⟶ _ => φ.app k (x.1, ⟨x.2, hx⟩)) h)
    (fun b _ => hY b.2) fun n' b hb hb₁ h => by
      have h₀ : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n' + 1⦌ 0).op b.2 =
          (boundaryVertex n 0).1 := by
        obtain ⟨i, hi⟩ := not_not.1 hb 0
        refine SSet.stdSimplex.ext _ _ fun _ => ?_
        exact le_antisymm ((SSet.stdSimplex.monotone_apply b.2 (Fin.zero_le i)).trans_eq hi)
          (Fin.zero_le _)
      have h₁ := hz _ hb₁
      rw [← hσ] at h₁
      convert h₁ using 1
      rw [← Category.comp_id σ, coneFamily_precomp]
      exact congrArg (fun y => (coneFamily (𝟙 _)).app _ (_, σ.app _ y)) (Subtype.ext h₀)
  have hFσ : interval.{u} ◁ Y.ι ≫ F = coneFamily σ := by
    let k : interval.{u} ⊗ (Y : SSet.{u}) ⟶ (V : SSet.{u}) :=
      Subcomplex.lift (interval.{u} ◁ Y.ι) (by
        rintro d _ ⟨x, rfl⟩
        exact x.2.2)
    have hk : k ≫ j = 𝟙 _ := by
      ext d x <;> rfl
    rw [← Category.id_comp (coneFamily σ), ← hk, Category.assoc, ← hF]
    rfl
  obtain ⟨c, hc, hcd⟩ := exists_coneFamily_eq F τ hFp hFv fun e t he => by
    have h := isCoCartesianEdge_family (apex σ) he ⟨t, hY t⟩
    rw [← apex_coneFamily, ← hFσ] at h
    exact h
  exact ⟨c, coneFamily_ext (by rw [coneFamily_precomp, hc, hFσ]) (by rw [Category.assoc, hcd, hστ]),
    hcd⟩

end Checks.MoritaMapping

end
