import Canon.Lemmas.ChainFactorization.Powers.Currying

/-!
# Powers of powers

Let `β : O ⊗ N(Fin_*) ⟶ N(Fin_*)` and `β' : O' ⊗ K ⟶ N(Fin_*)` be pairings. A diagram on `O'` in the
marked power of `q` along `β` is a diagram on `O' ⊗ O` in `q`, so the marked power along `β'` of the
marked power of `q` along `β` is a marked power of `q` (Lurie, *Higher algebra*, 2.2.5.3).

## Main results

* `FieldTheoryResults.DefectTriple.exists_iso_markedPowers`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {O O' O'' V K : SSet.{u}} {q : V ⟶ NFin.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}}
  {M : Set (O _⦋1⦌)} {β' : O' ⊗ K ⟶ NFin.{u}} {M' : Set (O' _⦋1⦌)} {β'' : O'' ⊗ K ⟶ NFin.{u}}
  {M'' : Set (O'' _⦋1⦌)}

/-- An isomorphism over pointed finite sets sends coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isIso {V' : SSet.{u}} {q' : V' ⟶ NFin.{u}} (g : V ⟶ V') [IsIso g]
    (h : g ≫ q' = q) {e : V _⦋1⦌} (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge q' (g.app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (t := inv g) (p := q) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by rw [← h, IsIso.inv_hom_id_assoc, Category.comp_id]⟩) ?_
  have hx : (inv g).app _ (g.app _ e) = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id g) _) e
  rwa [hx]

/-- An isomorphism over pointed finite sets acts on marked powers. -/
theorem exists_markedPowers_map {V' : SSet.{u}} {q' : V' ⟶ NFin.{u}} (g : V ⟶ V') [IsIso g]
    (h : g ≫ q' = q) (β' : O' ⊗ K ⟶ NFin.{u}) (M' : Set (O' _⦋1⦌)) :
    ∃ φ : (markedPowers q β' M' : SSet.{u}) ⟶ (markedPowers q' β' M' : SSet.{u}),
      φ ≫ markedPowers.proj q' β' M' = markedPowers.proj q β' M' ∧
        O' ◁ (φ ≫ (markedPowers q' β' M').ι) ≫ powers.eval q' β' =
          O' ◁ (markedPowers q β' M').ι ≫ powers.eval q β' ≫ g := by
  obtain ⟨l, hl, hlE⟩ := exists_powers_hom q' β' (markedPowers.proj q β' M')
    (O' ◁ (markedPowers q β' M').ι ≫ powers.eval q β' ≫ g) (by
      rw [Category.assoc, Category.assoc, h, powers.eval_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
      rfl)
  refine ⟨Subcomplex.lift l (range_le_fullSubcomplex l fun x e he => ?_), hl, hlE⟩
  refine (congrArg (IsCoCartesianEdge q') ((congrArg (fun z => (powers.eval q' β').app _ (e, z))
    (σ_naturality_apply l 0 x).symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hlE _)
      ((e, (markedPowers q β' M' : SSet.{u}).σ 0 x) : (O' ⊗ _) _⦋1⦌)))).mpr ?_
  exact isCoCartesianEdge_app_of_isIso g h ((vertex_mem_fullSubcomplex_iff _).1 x.2 e he)

/-- Isomorphic maps to pointed finite sets have isomorphic marked powers. -/
theorem exists_markedPowers_map_isIso {V' : SSet.{u}} {q' : V' ⟶ NFin.{u}} (g : V ⟶ V') [IsIso g]
    (h : g ≫ q' = q) (β' : O' ⊗ K ⟶ NFin.{u}) (M' : Set (O' _⦋1⦌)) :
    ∃ φ : (markedPowers q β' M' : SSet.{u}) ⟶ (markedPowers q' β' M' : SSet.{u}),
      φ ≫ markedPowers.proj q' β' M' = markedPowers.proj q β' M' ∧
        O' ◁ (φ ≫ (markedPowers q' β' M').ι) ≫ powers.eval q' β' =
          O' ◁ (markedPowers q β' M').ι ≫ powers.eval q β' ≫ g ∧ IsIso φ := by
  obtain ⟨φ, hφ, hφE⟩ := exists_markedPowers_map g h β' M'
  have h' : inv g ≫ q = q' := by rw [← h, IsIso.inv_hom_id_assoc]
  obtain ⟨ψ, hψ, hψE⟩ := exists_markedPowers_map (inv g) h' β' M'
  refine ⟨φ, hφ, hφE, ψ, ?_, ?_⟩
  · refine (cancel_mono (markedPowers q β' M').ι).1 (powers_hom_ext ?_ ?_)
    · exact (congrArg (φ ≫ ·) hψ).trans hφ
    · rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc, hψE]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hφE, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · refine (cancel_mono (markedPowers q' β' M').ι).1 (powers_hom_ext ?_ ?_)
    · exact (congrArg (ψ ≫ ·) hφ).trans hψ
    · rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc, hφE]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hψE, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]

/-- The value of a diagram in the marked power at a pair of simplices of the variables. -/
def iteratedEval (q : V ⟶ NFin.{u}) (β : O ⊗ NFin.{u} ⟶ NFin.{u}) (M : Set (O _⦋1⦌))
    (β' : O' ⊗ K ⟶ NFin.{u}) (M' : Set (O' _⦋1⦌)) :
    (O' ⊗ O) ⊗ (markedPowers (markedPowers.proj q β M) β' M' : SSet.{u}) ⟶ V :=
  powerVariables O' O _ ≫ O ◁ (O' ◁ (markedPowers (markedPowers.proj q β M) β' M').ι ≫
    powers.eval (markedPowers.proj q β M) β' ≫ (markedPowers q β M).ι) ≫ powers.eval q β

/-- **A marked power of a marked power is a marked power**, with the same values. -/
theorem exists_iso_markedPowers (hq : IsCoCartesianFibration q) (s : O'' ⟶ O' ⊗ O) [IsIso s]
    (hβ : β'' = s ▷ K ≫ powerVariables O' O K ≫ O ◁ β' ≫ β)
    (hM : ∀ o, O.σ 0 o ∈ M) (hM' : ∀ o, O'.σ 0 o ∈ M')
    (hM'' : ∀ e, e ∈ M'' ↔ (s.app _ e).1 ∈ M' ∧ (s.app _ e).2 ∈ M) :
    ∃ φ : (markedPowers (markedPowers.proj q β M) β' M' : SSet.{u}) ⟶
        (markedPowers q β'' M'' : SSet.{u}),
      φ ≫ markedPowers.proj q β'' M'' = markedPowers.proj (markedPowers.proj q β M) β' M' ∧
        O'' ◁ (φ ≫ (markedPowers q β'' M'').ι) ≫ powers.eval q β'' =
          s ▷ _ ≫ iteratedEval q β M β' M' ∧ IsIso φ := by
  let q' := markedPowers.proj q β M
  let E := powers.eval q β
  let E' := powers.eval q' β'
  let E'' := powers.eval q β''
  let X := markedPowers q' β' M'
  let Y := markedPowers q β'' M''
  -- from the iterated power
  have hval : iteratedEval q β M β' M' ≫ q =
      powerVariables O' O _ ≫ O ◁ (O' ◁ markedPowers.proj q' β' M' ≫ β') ≫ β := by
    have h : (O' ◁ X.ι ≫ E' ≫ (markedPowers q β M).ι) ≫ powers.proj q β =
        O' ◁ markedPowers.proj q' β' M' ≫ β' := by
      rw [Category.assoc, Category.assoc]
      refine (congrArg (O' ◁ X.ι ≫ ·) (powers.eval_comp q' β')).trans ?_
      rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      rfl
    rw [iteratedEval, Category.assoc, Category.assoc, powers.eval_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun g => powerVariables O' O _ ≫ O ◁ g ≫ β) h
  obtain ⟨l, hl, hlE⟩ := exists_powers_hom q β'' (markedPowers.proj q' β' M')
    (s ▷ _ ≫ iteratedEval q β M β' M') (by
      rw [Category.assoc, hval, hβ]
      ext d t
      rfl)
  have hlE' : ∀ {d : SimplexCategoryᵒᵖ} (o : O''.obj d) (x : (X : SSet.{u}).obj d),
      E''.app d (o, l.app d x) = E.app d ((s.app d o).2, (E'.app d ((s.app d o).1, x.1)).1) :=
    fun {d} o x => (ConcreteCategory.congr_hom (NatTrans.congr_app hlE d)
      ((o, x) : (O'' ⊗ (X : SSet.{u})).obj d) :)
  have hlM : ∀ x : (X : SSet.{u}) _⦋0⦌, l.app _ x ∈ markedVertices q β'' M'' := fun x e he => by
    obtain ⟨h₁, h₂⟩ := (hM'' e).1 he
    let w : (markedPowers q β M : SSet.{u}) _⦋1⦌ :=
      E'.app _ ((s.app _ e).1, ((X : SSet.{u}).σ 0 x).1)
    have hw : IsCoCartesianEdge q' w := (vertex_mem_fullSubcomplex_iff _).1 x.2 _ h₁
    refine (congrArg (IsCoCartesianEdge q) ((congrArg (fun z => E''.app _ (e, z))
      (σ_naturality_apply l 0 x).symm).trans (hlE' e _))).mpr ?_
    exact isCoCartesianEdge_eval_of_left hq.1
      ((vertex_mem_fullSubcomplex_iff _).1 ((markedPowers q β M : SSet.{u}).δ 1 w).2 _ h₂)
      ((isCoCartesianEdge_markedPowers_iff hq w).1 hw _)
  let φ : (X : SSet.{u}) ⟶ (Y : SSet.{u}) := Subcomplex.lift l (range_le_fullSubcomplex l hlM)
  -- to the iterated power
  obtain ⟨m, hm, hmE⟩ := exists_powers_hom q β (O' ◁ markedPowers.proj q β'' M'' ≫ β')
    (pairVariables O' O _ ≫ inv s ▷ _ ≫ O'' ◁ Y.ι ≫ E'') (by
      have h : O'' ◁ Y.ι ≫ E'' ≫ q = O'' ◁ markedPowers.proj q β'' M'' ≫ β'' := by
        refine (congrArg (O'' ◁ Y.ι ≫ ·) (powers.eval_comp q β'')).trans ?_
        rw [← MonoidalCategory.whiskerLeft_comp_assoc]
        rfl
      rw [Category.assoc, Category.assoc, Category.assoc, h, hβ, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
      ext d t
      rfl)
  have hs : ∀ {d : SimplexCategoryᵒᵖ} (o : O''.obj d), (inv s).app d (s.app d o) = o := fun {d} o =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id s) d) o
  have hmE' : ∀ {d : SimplexCategoryᵒᵖ} (o : O''.obj d) (y : (Y : SSet.{u}).obj d),
      E.app d ((s.app d o).2, m.app d ((s.app d o).1, y)) = E''.app d (o, y.1) := fun {d} o y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hmE d)
      (((s.app d o).2, ((s.app d o).1, y)) : (O ⊗ (O' ⊗ (Y : SSet.{u}))).obj d) :).trans
        (congrArg (fun z => E''.app d (z, y.1)) (hs o))
  have hmM : ∀ z : (O' ⊗ (Y : SSet.{u})) _⦋0⦌, m.app _ z ∈ markedVertices q β M := by
    intro ⟨o, y⟩ e he
    obtain ⟨e'', he''⟩ : ∃ e'', s.app _ e'' = (O'.σ 0 o, e) :=
      ⟨(inv s).app _ (O'.σ 0 o, e), ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.inv_hom_id s) _) ((O'.σ 0 o, e) : (O' ⊗ O) _⦋1⦌)⟩
    have h := (vertex_mem_fullSubcomplex_iff _).1 y.2 e'' ((hM'' e'').2 (by
      rw [he'']
      exact ⟨hM' o, he⟩))
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr h
    refine Eq.trans ?_ (hmE' e'' ((Y : SSet.{u}).σ 0 y))
    rw [he'']
    exact congrArg (fun z => E.app _ (e, z)) (σ_naturality_apply m 0 _).symm
  let m' : O' ⊗ (Y : SSet.{u}) ⟶ (markedPowers q β M : SSet.{u}) :=
    Subcomplex.lift m (range_le_fullSubcomplex m hmM)
  obtain ⟨k, hk, hkE⟩ := exists_powers_hom q' β' (markedPowers.proj q β'' M'') m' hm
  have hkE' : ∀ {d : SimplexCategoryᵒᵖ} (o : O'.obj d) (y : (Y : SSet.{u}).obj d),
      E'.app d (o, k.app d y) = m'.app d (o, y) := fun {d} o y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hkE d)
      ((o, y) : (O' ⊗ (Y : SSet.{u})).obj d) :)
  have hkM : ∀ y : (Y : SSet.{u}) _⦋0⦌, k.app _ y ∈ markedVertices q' β' M' := by
    intro y e' he'
    refine (congrArg (IsCoCartesianEdge q') ((congrArg (fun z => E'.app _ (e', z))
      (σ_naturality_apply k 0 y).symm).trans (hkE' e' _))).mpr ?_
    refine (isCoCartesianEdge_markedPowers_iff hq _).2 fun o => ?_
    obtain ⟨e'', he''⟩ : ∃ e'', s.app _ e'' = (e', O.σ 0 o) :=
      ⟨(inv s).app _ (e', O.σ 0 o), ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.inv_hom_id s) _) ((e', O.σ 0 o) : (O' ⊗ O) _⦋1⦌)⟩
    have h := (vertex_mem_fullSubcomplex_iff _).1 y.2 e'' ((hM'' e'').2 (by
      rw [he'']
      exact ⟨he', hM o⟩))
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr h
    refine Eq.trans ?_ (hmE' e'' ((Y : SSet.{u}).σ 0 y))
    rw [he'']
    rfl
  let ψ : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift k (range_le_fullSubcomplex k hkM)
  have hψφ : ψ ≫ markedPowers.proj q' β' M' = markedPowers.proj q β'' M'' := hk
  have hφψ : φ ≫ markedPowers.proj q β'' M'' = markedPowers.proj q' β' M' := hl
  refine ⟨φ, hl, hlE, ψ, ?_, ?_⟩
  · refine (cancel_mono X.ι).1 (powers_hom_ext ?_ ?_)
    · exact (congrArg (φ ≫ ·) hψφ).trans hφψ
    · refine (cancel_mono (markedPowers q β M).ι).1 (powers_hom_ext ?_ ?_)
      · have h : ∀ r : (X : SSet.{u}) ⟶ (X : SSet.{u}), (O' ◁ (r ≫ X.ι) ≫ E') ≫ q' =
            O' ◁ (r ≫ markedPowers.proj q' β' M') ≫ β' := fun r => by
          rw [Category.assoc]
          refine (congrArg (O' ◁ (r ≫ X.ι) ≫ ·) (powers.eval_comp q' β')).trans ?_
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
          rfl
        refine (h (φ ≫ ψ)).trans (Eq.trans ?_ (h (𝟙 _)).symm)
        rw [Category.assoc, hψφ, hφψ, Category.id_comp]
      · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨o, ⟨o', x⟩⟩ => ?_
        obtain ⟨o'', ho''⟩ : ∃ o'', s.app _ o'' = (o', o) :=
          ⟨(inv s).app _ (o', o), ConcreteCategory.congr_hom (NatTrans.congr_app
            (IsIso.inv_hom_id s) _) ((o', o) : (O' ⊗ O).obj d)⟩
        have h := (hmE' o'' (φ.app _ x)).trans (hlE' o'' x)
        rw [ho''] at h
        exact (congrArg (fun z => E.app _ (o, z.1)) (hkE' o' (φ.app _ x))).trans h
  · refine (cancel_mono Y.ι).1 (powers_hom_ext ?_ ?_)
    · exact (congrArg (ψ ≫ ·) hφψ).trans hψφ
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨o, y⟩ => ?_
      exact (hlE' o (ψ.app _ y)).trans ((congrArg (fun z => E.app _ ((s.app _ o).2, z.1))
        (hkE' _ y)).trans (hmE' o y))

end FieldTheoryResults.DefectTriple

end
