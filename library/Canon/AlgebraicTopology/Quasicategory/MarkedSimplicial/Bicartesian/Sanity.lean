import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet.BicartesianSanity

open SSet SSet.MarkedOver SSet.DoublyMarkedOver

def ι₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

def pt₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)

lemma ι₀₁_not_degenerate : ι₀₁ ∉ (Δ[1] : SSet.{0}).degenerate 1 := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate]
  exact stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1

def emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

noncomputable def vertex₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ 1)

lemma cartesianEdges_id (S : SSet.{0}) : cartesianEdges (𝟙 S) = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id τ }⟩⟩

lemma cocartesianEdges_id (S : SSet.{0}) : cocartesianEdges (𝟙 S) = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id τ }⟩⟩

def vert {A : SSet.{0}} {m : ℕ} (f : A ⟶ Δ[m]) (x : A _⦋0⦌) : Fin (m + 1) := f.app _ x 0

lemma vertex_ext {m : ℕ} {x y : (Δ[m] : SSet.{0}) _⦋0⦌} (h : x 0 = y 0) : x = y :=
  stdSimplex.ext _ _ fun j => by fin_cases j; exact h

lemma hom_ext_vert {A : SSet.{0}} {m : ℕ} {f g : A ⟶ Δ[m]} (h : ∀ x, vert f x = vert g x) :
    f = g := by
  ext ⟨n⟩ s
  induction n using SimplexCategory.rec with | _ d => ?_
  apply stdSimplex.ext
  intro j
  have hf : f.app _ s j = vert f (A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s) := by
    unfold vert; rw [NatTrans.naturality_apply]; rfl
  have hg : g.app _ s j = vert g (A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s) := by
    unfold vert; rw [NatTrans.naturality_apply]; rfl
  exact hf.trans ((h _).trans hg.symm)

variable {n m : ℕ} {i : Fin (n + 3)}

abbrev hv (i : Fin (n + 3)) (j : Fin (n + 3)) : (Λ[n + 2, i] : SSet.{0}) _⦋0⦌ :=
  horn.const n i j _

lemma horn_vertex_eq (x : (Λ[n + 2, i] : SSet.{0}) _⦋0⦌) : x = hv i (x.1 0) :=
  Subtype.ext (vertex_ext rfl)

lemma vert_le (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ Δ[m]) (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) : vert σ (hv i a) ≤ vert σ (hv i b) := by
  have ha : hv i a = (Λ[n + 2, i] : SSet.{0}).δ 1 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  have hb : hv i b = (Λ[n + 2, i] : SSet.{0}).δ 0 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  unfold vert
  rw [ha, hb, SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply,
    NatTrans.naturality_apply]
  exact stdSimplex.monotone_apply _ (Fin.zero_le (1 : Fin 2))

lemma hasLift_of_monotone {k : ℕ} {σ : (Λ[n + 2, i] : SSet.{0}) ⟶ Δ[m]} {p : Δ[m] ⟶ Δ[k]}
    {τ : Δ[n + 2] ⟶ Δ[k]} (sq : CommSq σ Λ[n + 2, i].ι p τ)
    (hmono : Monotone fun j => vert σ (hv i j)) : sq.HasLift := by
  let l : (Δ[n + 2] : SSet.{0}) ⟶ Δ[m] :=
    stdSimplex.map (SimplexCategory.mkHom ⟨fun j => vert σ (hv i j), hmono⟩)
  have hl : Λ[n + 2, i].ι ≫ l = σ := hom_ext_vert fun x => by
    rw [horn_vertex_eq x]; rfl
  refine ⟨⟨{ l := l, fac_left := hl, fac_right := hom_ext_vert fun y => ?_ }⟩⟩
  have hy : y = Λ[n + 2, i].ι.app _ (hv i (y 0)) := vertex_ext rfl
  rw [hy]
  change vert (Λ[n + 2, i].ι ≫ l ≫ p) _ = vert (Λ[n + 2, i].ι ≫ τ) _
  rw [← sq.w, ← Category.assoc, hl]

lemma vert_edge (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ Δ[m]) (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) :
    vert σ (hv i a) = σ.app _ (horn.edge _ i a b hab H) 0 ∧
      vert σ (hv i b) = σ.app _ (horn.edge _ i a b hab H) 1 := by
  have ha : hv i a = (Λ[n + 2, i] : SSet.{0}).δ 1 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  have hb : hv i b = (Λ[n + 2, i] : SSet.{0}).δ 0 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  unfold vert
  rw [ha, hb, SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply,
    NatTrans.naturality_apply]
  exact ⟨rfl, rfl⟩

lemma vert_std {N k : ℕ} (τ : (Δ[N] : SSet.{0}) ⟶ Δ[k]) (j : Fin (N + 1)) :
    vert τ (stdSimplex.const N j _) = yonedaEquiv τ j := by
  have : stdSimplex.const N j (op ⦋0⦌) =
      (Δ[N] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋N⦌ j).op
        (stdSimplex.objEquiv.symm (𝟙 _)) := vertex_ext rfl
  unfold vert
  rw [this, NatTrans.naturality_apply]
  rfl

lemma vert_sq {N k : ℕ} {i' : Fin (N + 3)} {σ : (Λ[N + 2, i'] : SSet.{0}) ⟶ Δ[m]} {p : Δ[m] ⟶ Δ[k]}
    {τ : Δ[N + 2] ⟶ Δ[k]} (sq : CommSq σ Λ[N + 2, i'].ι p τ) (j : Fin (N + 3)) :
    vert p (σ.app _ (hv (n := N) i' j)) = yonedaEquiv τ j := by
  have h : stdSimplex.const (N + 2) j (op ⦋0⦌) = Λ[N + 2, i'].ι.app _ (hv i' j) :=
    vertex_ext rfl
  rw [← vert_std τ j, h]
  change vert (σ ≫ p) (hv i' j) = vert (Λ[N + 2, i'].ι ≫ τ) (hv i' j)
  rw [sq.w]

lemma monotone_of_three {k : ℕ} {i : Fin (k + 4)} (σ : (Λ[k + 3, i] : SSet.{0}) ⟶ Δ[m]) :
    Monotone fun j => vert σ (hv i j) := by
  rw [Fin.monotone_iff_le_succ]
  intro j
  exact vert_le σ _ _ (Fin.castSucc_le_succ j) (Finset.card_le_three.trans (by omega))

lemma innerFibration_std {m k : ℕ} (p : (Δ[m] : SSet.{0}) ⟶ Δ[k]) : InnerFibration p := by
  refine ⟨fun _ _ _ hf => ?_⟩
  obtain @⟨n, i, h0, hn⟩ := hf
  refine ⟨fun {σ τ} sq => hasLift_of_monotone sq ?_⟩
  cases n with
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases i
    · exact absurd h0 (by decide)
    · fin_cases j
      · exact vert_le σ 0 1 (by decide) (by decide)
      · exact vert_le σ 1 2 (by decide) (by decide)
    · exact absurd hn (by decide)
  | succ k => exact monotone_of_three σ

noncomputable abbrev pσ : (Δ[2] : SSet.{0}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ 1)

def s₁ : Fin 3 → Fin 2 := ![0, 1, 1]

lemma pσ_apply {d : ℕ} (x : (Δ[2] : SSet.{0}) _⦋d⦌) (j : Fin (d + 1)) :
    pσ.app _ x j = s₁ (x j) := by
  have h : ∀ a : Fin 3, (SimplexCategory.σ (1 : Fin 2)).toOrderHom a = s₁ a := by decide
  exact h (x j)

lemma vert_pσ (x : (Δ[2] : SSet.{0}) _⦋0⦌) : vert pσ x = s₁ (x 0) := pσ_apply x 0

lemma cart_of (e : (Δ[2] : SSet.{0}) _⦋1⦌) (he : e 0 = e 1 ∨ e 0 = 0) :
    e ∈ cartesianEdges pσ := by
  intro n σ τ hσ sq
  apply hasLift_of_monotone sq
  cases n with
  | succ k => exact monotone_of_three σ
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · obtain ⟨h1, h2⟩ := vert_edge σ 1 2 (by decide) (by decide)
      have h02 := vert_le σ 0 2 (by decide) (by decide)
      have t : yonedaEquiv τ 0 ≤ yonedaEquiv τ 1 :=
        stdSimplex.monotone_apply (yonedaEquiv τ) (show (0 : Fin 3) ≤ 1 by decide)
      rw [← vert_sq sq, ← vert_sq sq, vert_pσ, vert_pσ] at t
      have hσ' : σ.app _ (horn.edge _ (Fin.last _) 1 2 (by decide) (by decide)) = e := hσ
      rw [hσ'] at h1 h2
      change vert σ (hv _ 0) ≤ vert σ (hv _ 1)
      change s₁ (vert σ (hv _ 0)) ≤ s₁ (vert σ (hv _ 1)) at t
      generalize vert σ (hv _ 0) = a at *
      generalize vert σ (hv _ 1) = b at *
      generalize vert σ (hv _ 2) = c at *
      generalize e 0 = x at *
      generalize e 1 = y at *
      revert a b c x y t h02 he h1 h2
      decide
    · exact vert_le σ 1 2 (by decide) (by decide)

lemma cocart_of (e : (Δ[2] : SSet.{0}) _⦋1⦌) (he : e 0 = e 1 ∨ e 1 = 1) :
    e ∈ cocartesianEdges pσ := by
  intro n σ τ hσ sq
  apply hasLift_of_monotone sq
  cases n with
  | succ k => exact monotone_of_three σ
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · exact vert_le σ 0 1 (by decide) (by decide)
    · obtain ⟨h0, h1⟩ := vert_edge σ 0 1 (by decide) (by decide)
      have h02 := vert_le σ 0 2 (by decide) (by decide)
      have t : yonedaEquiv τ 1 ≤ yonedaEquiv τ 2 :=
        stdSimplex.monotone_apply (yonedaEquiv τ) (show (1 : Fin 3) ≤ 2 by decide)
      rw [← vert_sq sq, ← vert_sq sq, vert_pσ, vert_pσ] at t
      have hσ' : σ.app _ (horn.edge _ 0 0 1 (by decide) (by decide)) = e := hσ
      rw [hσ'] at h0 h1
      change vert σ (hv _ 1) ≤ vert σ (hv _ 2)
      change s₁ (vert σ (hv _ 1)) ≤ s₁ (vert σ (hv _ 2)) at t
      generalize vert σ (hv _ 0) = a at *
      generalize vert σ (hv _ 1) = b at *
      generalize vert σ (hv _ 2) = c at *
      generalize e 0 = x at *
      generalize e 1 = y at *
      revert a b c x y t h02 he h0 h1
      decide

lemma edge_cases (f : (Δ[1] : SSet.{0}) _⦋1⦌) (hf : ¬ f 0 = f 1) : f 0 = 0 ∧ f 1 = 1 := by
  have : f 0 ≤ f 1 := stdSimplex.monotone_apply f (show (0 : Fin 2) ≤ 1 by decide)
  revert this hf
  generalize f 0 = a
  generalize f 1 = b
  revert a b
  decide

theorem test_correspondence : IsBicartesianFibration pσ :=
  { innerFibration := innerFibration_std _
    exists_cartesian f y hy := by
      have hy' : s₁ (y 0) = f 1 := (vert_pσ y).symm.trans (congrArg (fun v => v 0) hy)
      by_cases hf : f 0 = f 1
      · refine ⟨stdSimplex.edge 2 (y 0) (y 0) le_rfl, cart_of _ (Or.inl rfl), vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        rw [pσ_apply]
        fin_cases j
        · exact hy'.trans hf.symm
        · exact hy'
      · obtain ⟨h0, h1⟩ := edge_cases f hf
        refine ⟨stdSimplex.edge 2 0 (y 0) (Fin.zero_le _), cart_of _ (Or.inr rfl), vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        rw [pσ_apply]
        fin_cases j
        · exact h0.symm
        · exact hy'
    exists_cocartesian f x hx := by
      have hx' : s₁ (x 0) = f 0 := (vert_pσ x).symm.trans (congrArg (fun v => v 0) hx)
      by_cases hf : f 0 = f 1
      · refine ⟨stdSimplex.edge 2 (x 0) (x 0) le_rfl, cocart_of _ (Or.inl rfl), vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        rw [pσ_apply]
        fin_cases j
        · exact hx'
        · exact hx'.trans hf
      · obtain ⟨h0, h1⟩ := edge_cases f hf
        have hx0 : x 0 = 0 := by
          rw [h0] at hx'
          generalize x 0 = a at hx' ⊢
          revert a
          decide
        refine ⟨stdSimplex.edge 2 0 1 (by decide), cocart_of _ (Or.inr rfl),
          vertex_ext hx0.symm, stdSimplex.ext _ _ fun j => ?_⟩
        rw [pσ_apply]
        fin_cases j
        · exact h0.symm
        · exact h1.symm }

lemma vert_comp {A B : SSet.{0}} (f : A ⟶ B) (g : B ⟶ Δ[m]) (x : A _⦋0⦌) :
    vert g (f.app _ x) = vert (f ≫ g) x := rfl

lemma not_hasLift {N k : ℕ} {i' : Fin (N + 3)} {σ : (Λ[N + 2, i'] : SSet.{0}) ⟶ Δ[m]}
    {p : Δ[m] ⟶ Δ[k]} {τ : Δ[N + 2] ⟶ Δ[k]} (sq : CommSq σ Λ[N + 2, i'].ι p τ)
    (a b : Fin (N + 3)) (hab : a ≤ b) (h : vert σ (hv i' b) < vert σ (hv i' a)) :
    ¬ sq.HasLift := by
  rintro ⟨⟨l⟩⟩
  have hv' : ∀ j, yonedaEquiv l.l j = vert σ (hv i' j) := fun j => by
    have hj : stdSimplex.const (N + 2) j (op ⦋0⦌) = Λ[N + 2, i'].ι.app _ (hv i' j) :=
      vertex_ext rfl
    rw [← vert_std, hj, vert_comp, l.fac_left]
  have := stdSimplex.monotone_apply (yonedaEquiv l.l) hab
  simp only [hv'] at this
  exact absurd this (not_le.2 h)

noncomputable abbrev p₀ : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

lemma hom_ext_Δ₀ {A : SSet.{0}} (f g : A ⟶ Δ[0]) : f = g :=
  hom_ext_vert fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm

lemma vertex_Δ₀ (x : (Δ[0] : SSet.{0}) _⦋0⦌) : x = stdSimplex.const 0 0 _ :=
  vertex_ext ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)

noncomputable abbrev constΔ₁ (a : Fin 2) : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ a)

theorem edge_not_cartesian : ι₀₁ ∉ cartesianEdges p₀ := by
  intro h
  have w : stdSimplex.δ (0 : Fin 2) ≫ constΔ₁ 1 = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _ :=
    hom_ext_vert fun x => by rw [vertex_Δ₀ x]; rfl
  let σ := horn₂₂.isPushout.desc _ _ w
  have hσ : σ.app _ (horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2)
      (Fin.le_last _) (by decide)) = ι₀₁ := by
    have : horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2) (Fin.le_last _)
        (by decide) = horn₂₂.ι₁₂.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₂.ι₁₂ ≫ σ).app _ ι₀₁ = ι₀₁
    rw [IsPushout.inr_desc]
    rfl
  let τ : (Δ[2] : SSet.{0}) ⟶ Δ[0] := stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
  have sq : CommSq σ Λ[2, 2].ι p₀ τ := ⟨hom_ext_Δ₀ _ _⟩
  refine not_hasLift sq 0 1 (by decide) ?_ (h 0 σ τ hσ sq)
  have h0 : hv (n := 0) 2 0 = horn₂₂.ι₀₂.app _ (stdSimplex.const 1 0 _) :=
    Subtype.ext (vertex_ext rfl)
  have h1 : hv (n := 0) 2 1 = horn₂₂.ι₁₂.app _ (stdSimplex.const 1 0 _) :=
    Subtype.ext (vertex_ext rfl)
  rw [h0, h1, vert_comp, vert_comp, IsPushout.inl_desc, IsPushout.inr_desc]
  decide

theorem edge_not_cocartesian : ι₀₁ ∉ cocartesianEdges p₀ := by
  intro h
  have w : stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _ = stdSimplex.δ (1 : Fin 2) ≫ constΔ₁ 0 :=
    hom_ext_vert fun x => by rw [vertex_Δ₀ x]; rfl
  let σ := horn₂₀.isPushout.desc _ _ w
  have hσ : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = ι₀₁ := by
    have : horn.edge 2 0 0 1 (Fin.zero_le _) (by decide) = horn₂₀.ι₀₁.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₀.ι₀₁ ≫ σ).app _ ι₀₁ = ι₀₁
    rw [IsPushout.inl_desc]
    rfl
  let τ : (Δ[2] : SSet.{0}) ⟶ Δ[0] := stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
  have sq : CommSq σ Λ[2, 0].ι p₀ τ := ⟨hom_ext_Δ₀ _ _⟩
  refine not_hasLift sq 1 2 (by decide) ?_ (h 0 σ τ hσ sq)
  have h1 : hv (n := 0) 0 1 = horn₂₀.ι₀₁.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  have h2 : hv (n := 0) 0 2 = horn₂₀.ι₀₂.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  rw [h1, h2, vert_comp, vert_comp, IsPushout.inl_desc, IsPushout.inr_desc]
  decide

def e₀₂ : (Δ[2] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 2 0 2 (by decide)

theorem e₀₂_mem_cartesianEdges : e₀₂ ∈ cartesianEdges pσ := cart_of _ (Or.inr rfl)

theorem e₀₂_not_mem_cocartesianEdges : e₀₂ ∉ cocartesianEdges pσ := by
  intro h
  let f₀₂ : (Δ[1] : SSet.{0}) ⟶ Δ[2] := yonedaEquiv.symm e₀₂
  let f₀₁ : (Δ[1] : SSet.{0}) ⟶ Δ[2] := yonedaEquiv.symm (stdSimplex.edge 2 0 1 (by decide))
  have w : stdSimplex.δ (1 : Fin 2) ≫ f₀₂ = stdSimplex.δ (1 : Fin 2) ≫ f₀₁ :=
    hom_ext_vert fun x => by rw [vertex_Δ₀ x]; rfl
  let σ := horn₂₀.isPushout.desc _ _ w
  have hσ : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = e₀₂ := by
    have : horn.edge 2 0 0 1 (Fin.zero_le _) (by decide) = horn₂₀.ι₀₁.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₀.ι₀₁ ≫ σ).app _ ι₀₁ = e₀₂
    rw [IsPushout.inl_desc]
    rfl
  let τ : (Δ[2] : SSet.{0}) ⟶ Δ[1] :=
    yonedaEquiv.symm (stdSimplex.triangle (n := 1) 0 1 1 (by decide) (by decide))
  have h0 : hv (n := 0) 0 0 = horn₂₀.ι₀₁.app _ (stdSimplex.const 1 0 _) :=
    Subtype.ext (vertex_ext rfl)
  have h1 : hv (n := 0) 0 1 = horn₂₀.ι₀₁.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  have h2 : hv (n := 0) 0 2 = horn₂₀.ι₀₂.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  have sq : CommSq σ Λ[2, 0].ι pσ τ := ⟨hom_ext_vert fun x => by
    rw [horn_vertex_eq x]
    generalize x.1 0 = j
    change vert pσ (σ.app _ _) = vert τ (stdSimplex.const 2 j _)
    rw [vert_pσ, vert_std]
    fin_cases j
    · show s₁ (vert σ (hv (n := 0) 0 0)) = yonedaEquiv τ 0
      rw [h0, vert_comp, IsPushout.inl_desc]; decide
    · show s₁ (vert σ (hv (n := 0) 0 1)) = yonedaEquiv τ 1
      rw [h1, vert_comp, IsPushout.inl_desc]; decide
    · show s₁ (vert σ (hv (n := 0) 0 2)) = yonedaEquiv τ 2
      rw [h2, vert_comp, IsPushout.inr_desc]; decide⟩
  refine not_hasLift sq 1 2 (by decide) ?_ (h 0 σ τ hσ sq)
  rw [h1, h2, vert_comp, vert_comp, IsPushout.inl_desc, IsPushout.inr_desc]
  decide

theorem isBicartesianFibration_id (S : SSet.{0}) : IsBicartesianFibration (𝟙 S) :=
  { innerFibration := ⟨MorphismProperty.id_mem _ _⟩
    exists_cartesian f y hy := ⟨f, by simp [cartesianEdges_id], by simpa using hy.symm, rfl⟩
    exists_cocartesian f x hx := ⟨f, by simp [cocartesianEdges_id], by simpa using hx.symm, rfl⟩ }

theorem not_isBicartesianFibration_vertex₀ : ¬ IsBicartesianFibration vertex₀ := by
  intro h
  have hx : vertex₀.app _ pt₀ = (Δ[1] : SSet.{0}).δ 1 ι₀₁ := by
    apply stdSimplex.ext; intro i; fin_cases i; rfl
  obtain ⟨e, -, -, he⟩ := h.exists_cocartesian ι₀₁ pt₀ hx
  have h1 := congrArg (fun s : (Δ[1] : SSet.{0}) _⦋1⦌ => s 1) he
  change (SimplexCategory.δ 1).toOrderHom ((stdSimplex.objEquiv e).toOrderHom 1) = (1 : Fin 2)
    at h1
  have h0 : (stdSimplex.objEquiv e).toOrderHom 1 = (0 : Fin 1) := Fin.eq_zero _
  rw [h0] at h1
  exact absurd h1 (by decide)

def sharpOrFlat (b : Bool) : Set ((Δ[1] : SSet.{0}) _⦋1⦌) :=
  if b then Set.univ else (Δ[1] : SSet.{0}).degenerate 1

lemma degenerate_subset_sharpOrFlat (b : Bool) :
    (Δ[1] : SSet.{0}).degenerate 1 ⊆ sharpOrFlat b := by
  cases b
  · exact subset_rfl
  · exact Set.subset_univ _

def markedΔ₁ (sharp₀ sharp₁ : Bool) : DoublyMarkedOver (Δ[1] : SSet.{0}) where
  obj := Δ[1]
  hom := 𝟙 _
  marked i := if i = 0 then sharpOrFlat sharp₀ else sharpOrFlat sharp₁
  degenerate_subset i := by
    split
    · exact degenerate_subset_sharpOrFlat _
    · exact degenerate_subset_sharpOrFlat _

theorem isEmpty_hom_sharp_to_secondFlat : IsEmpty (markedΔ₁ true true ⟶ markedΔ₁ true false) := by
  refine ⟨fun f => ?_⟩
  have hf : f.hom = 𝟙 _ := by simpa [markedΔ₁] using f.w
  have := f.map_mem 1 ι₀₁ (Set.mem_univ _ : ι₀₁ ∈ Set.univ)
  have h2 : f.hom.app _ ι₀₁ = ι₀₁ := by rw [hf]; rfl
  rw [h2] at this
  exact ι₀₁_not_degenerate this

theorem isEmpty_hom_sharp_to_firstFlat : IsEmpty (markedΔ₁ true true ⟶ markedΔ₁ false true) := by
  refine ⟨fun f => ?_⟩
  have hf : f.hom = 𝟙 _ := by simpa [markedΔ₁] using f.w
  have := f.map_mem 0 ι₀₁ (Set.mem_univ _ : ι₀₁ ∈ Set.univ)
  have h2 : f.hom.app _ ι₀₁ = ι₀₁ := by rw [hf]; rfl
  rw [h2] at this
  exact ι₀₁_not_degenerate this

theorem forgetCocartesian_marked :
    (forgetCocartesian.obj (markedΔ₁ true false)).marked () = (Δ[1] : SSet.{0}).degenerate 1 :=
  rfl

theorem extend_marked_other (M : MarkedOver (Δ[1] : SSet.{0}) Unit) :
    ((extend (fun _ : Unit => (0 : Fin 2))).obj M).marked 1 = M.obj.degenerate 1 := by
  ext e
  simp [extend]

theorem restrict_extend_marked (M : MarkedOver (Δ[1] : SSet.{0}) Unit) :
    ((restrict (fun _ : Unit => (0 : Fin 2))).obj
      ((extend (fun _ : Unit => (0 : Fin 2))).obj M)).marked () = M.marked () := by
  ext e
  exact ⟨fun h => Or.elim h (fun hd => M.degenerate_subset () hd) (fun ⟨_, _, hk⟩ => hk),
    fun h => Or.inr ⟨(), rfl, h⟩⟩

theorem edge_mem_tensor_marked {S : SSet.{0}} (M : DoublyMarkedOver S) (i : Fin 2)
    (e : M.obj _⦋1⦌) (he : e ∈ M.marked i) :
    ((ι₀₁, e) : (Δ[1] ⊗ M.obj : SSet.{0}) _⦋1⦌) ∈ (tensor Δ[1] M).marked i :=
  he

def sharpSelf (S : SSet.{0}) : DoublyMarkedOver S :=
  ⟨S, 𝟙 S, fun _ => Set.univ, fun _ => Set.subset_univ _⟩

theorem mapping_to_sharpSelf_subsingleton {S : SSet.{0}} (M : DoublyMarkedOver S)
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((mapping M (sharpSelf S)).obj n) := by
  refine ⟨fun φ ψ => ?_⟩
  change tensor _ M ⟶ sharpSelf S at φ ψ
  apply Hom.ext
  have h1 := φ.w
  have h2 := ψ.w
  simp only [sharpSelf, Category.comp_id] at h1 h2
  rw [h1, h2]

theorem homEquiv'_eq_tensorProj_comp {S : SSet.{0}} (M N : DoublyMarkedOver S) (f : M ⟶ N) :
    (SimplicialCategory.homEquiv' M N f : tensor Δ[0] M ⟶ N).hom = snd _ _ ≫ f.hom :=
  rfl

theorem sHomComp_homEquiv' {S : SSet.{0}} {M N Z : DoublyMarkedOver S} (f : M ⟶ N)
    (g : N ⟶ Z) :
    (SimplicialCategory.sHomComp M N Z).app _
        (SimplicialCategory.homEquiv' M N f, SimplicialCategory.homEquiv' N Z g) =
      SimplicialCategory.homEquiv' M Z (f ≫ g) := by
  change tensorGraph (tensorProj Δ[0] M ≫ f) ≫ tensorProj Δ[0] N ≫ g = tensorProj Δ[0] M ≫ f ≫ g
  apply Hom.ext
  change lift (fst _ _) (snd _ _ ≫ f.hom) ≫ snd _ _ ≫ g.hom = snd _ _ ≫ f.hom ≫ g.hom
  rw [lift_snd_assoc, Category.assoc]

theorem mappingObjEquiv_map {S : SSet.{0}} (M N : DoublyMarkedOver S) {m n : SimplexCategory}
    (θ : m ⟶ n) (φ : (mapping M N).obj (op n)) :
    mappingObjEquiv M N m ((mapping M N).map θ.op φ) =
      (tensorLeft M).map (stdSimplex.map θ) ≫ mappingObjEquiv M N n φ :=
  rfl

section TensorHomEquiv

universe u

variable {S : SSet.{u}} {ι : Type}

abbrev tensorTopSimplex (n : SimplexCategory) : (stdSimplex.{u}.obj n).obj (op n) :=
  yonedaEquiv (𝟙 _)

def tensorCurry {K : SSet.{u}} {M N : MarkedOver S ι} (φ : tensor K M ⟶ N) :
    K ⟶ mapping M N where
  app n := TypeCat.ofHom fun k =>
    ((tensorLeft M).map (yonedaEquiv.symm k) ≫ φ : tensor (stdSimplex.obj n.unop) M ⟶ N)
  naturality n m θ := by
    ext k
    apply Hom.ext
    change yonedaEquiv.symm (K.map θ k) ▷ M.obj ≫ φ.hom =
      stdSimplex.map θ.unop ▷ M.obj ≫ yonedaEquiv.symm k ▷ M.obj ≫ φ.hom
    rw [← comp_whiskerRight_assoc, yonedaEquiv_symm_naturality_left]
    rfl

def mappingEvalAt {K : SSet.{u}} {M N : MarkedOver S ι} (g : K ⟶ mapping M N)
    (n : SimplexCategoryᵒᵖ) (k : K.obj n) (x : M.obj.obj n) : N.obj.obj n :=
  let ψ : tensor (stdSimplex.obj n.unop) M ⟶ N := g.app n k
  ψ.hom.app n (tensorTopSimplex n.unop, x)

lemma mappingEvalAt_naturality {K : SSet.{u}} {M N : MarkedOver S ι} (g : K ⟶ mapping M N)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (k : K.obj n) (x : M.obj.obj n) :
    mappingEvalAt g m (K.map θ k) (M.obj.map θ x) = N.obj.map θ (mappingEvalAt g n k x) := by
  have hg := ConcreteCategory.congr_hom (g.naturality θ) k
  let ψ : tensor (stdSimplex.obj n.unop) M ⟶ N := g.app n k
  have hx := ConcreteCategory.congr_hom (ψ.hom.naturality θ)
    ((tensorTopSimplex n.unop, x) : (stdSimplex.obj n.unop ⊗ M.obj).obj n)
  have htop : (stdSimplex.map θ.unop).app m (tensorTopSimplex m.unop) =
      (stdSimplex.obj n.unop).map θ (tensorTopSimplex n.unop) := by
    rw [tensorTopSimplex, tensorTopSimplex, ← yonedaEquiv_comp, ← Quiver.Hom.op_unop θ,
      yonedaEquiv_naturality, Category.id_comp, Category.comp_id]
    rfl
  have hg' : (g.app m (K.map θ k) : tensor (stdSimplex.obj m.unop) M ⟶ N) =
      (tensorLeft M).map (stdSimplex.map θ.unop) ≫ ψ := hg
  calc mappingEvalAt g m (K.map θ k) (M.obj.map θ x)
      = ψ.hom.app m
          ((stdSimplex.map θ.unop).app m (tensorTopSimplex m.unop), M.obj.map θ x) := by
        unfold mappingEvalAt; rw [hg']; rfl
    _ = ψ.hom.app m ((stdSimplex.obj n.unop ⊗ M.obj).map θ (tensorTopSimplex n.unop, x)) := by
        rw [htop]; rfl
    _ = _ := hx

lemma mappingEvalAt_map {K : SSet.{u}} {M N : MarkedOver S ι} (g : K ⟶ mapping M N)
    {n m : SimplexCategoryᵒᵖ} (α : m.unop ⟶ n.unop) (k : K.obj n) (x : M.obj.obj m) :
    mappingEvalAt g m (K.map α.op k) x =
      (g.app n k : tensor (stdSimplex.obj n.unop) M ⟶ N).hom.app m
        (yonedaEquiv (stdSimplex.map α), x) := by
  have hg := ConcreteCategory.congr_hom (g.naturality α.op) k
  let ψ : tensor (stdSimplex.obj n.unop) M ⟶ N := g.app n k
  have hg' : (g.app m (K.map α.op k) : tensor (stdSimplex.obj m.unop) M ⟶ N) =
      (tensorLeft M).map (stdSimplex.map α) ≫ ψ := hg
  unfold mappingEvalAt
  rw [hg']
  rfl

def tensorUncurry {K : SSet.{u}} {M N : MarkedOver S ι} (g : K ⟶ mapping M N) :
    tensor K M ⟶ N where
  hom :=
    { app n := TypeCat.ofHom fun p => mappingEvalAt g n p.1 p.2
      naturality n m θ := by
        ext ⟨k, x⟩
        exact mappingEvalAt_naturality g θ k x }
  w := by
    ext n ⟨k, x⟩
    let ψ : tensor (stdSimplex.obj n.unop) M ⟶ N := g.app n k
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ψ.w n)
      ((tensorTopSimplex n.unop, x) : (stdSimplex.obj n.unop ⊗ M.obj).obj n)
  map_mem i e he := by
    let ψ : tensor (stdSimplex.obj ⦋1⦌) M ⟶ N := g.app _ e.1
    exact ψ.map_mem i ((tensorTopSimplex ⦋1⦌, e.2) : (stdSimplex.obj ⦋1⦌ ⊗ M.obj) _⦋1⦌) he

def tensorHomEquiv (K : SSet.{u}) (M N : MarkedOver S ι) :
    (K ⟶ mapping M N) ≃ (tensor K M ⟶ N) where
  toFun := tensorUncurry
  invFun := tensorCurry
  left_inv g := by
    ext n k
    apply Hom.ext
    ext m ⟨a, x⟩
    obtain ⟨α, rfl⟩ : ∃ α, a = yonedaEquiv (stdSimplex.map α) :=
      ⟨stdSimplex.objEquiv a, by rw [yonedaEquiv_map, Equiv.symm_apply_apply]⟩
    have hk : (yonedaEquiv.symm k).app m (yonedaEquiv (stdSimplex.map α)) = K.map α.op k := by
      rw [← yonedaEquiv_comp, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    change mappingEvalAt g m ((yonedaEquiv.symm k).app m (yonedaEquiv (stdSimplex.map α))) x = _
    rw [hk, mappingEvalAt_map]
    rfl
  right_inv φ := by
    apply Hom.ext
    ext n ⟨k, x⟩
    have hk : (yonedaEquiv.symm k).app n (tensorTopSimplex n.unop) = k := by
      rw [tensorTopSimplex, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    change φ.hom.app n ((yonedaEquiv.symm k).app n (tensorTopSimplex n.unop), x) = _
    rw [hk]
    rfl

theorem tensorHomEquiv_symm_naturality_left {K L : SSet.{u}} {M N : MarkedOver S ι}
    (f : K ⟶ L) (φ : tensor L M ⟶ N) :
    (tensorHomEquiv K M N).symm ((tensorLeft M).map f ≫ φ) =
      f ≫ (tensorHomEquiv L M N).symm φ := by
  ext n k
  apply Hom.ext
  change yonedaEquiv.symm k ▷ M.obj ≫ f ▷ M.obj ≫ φ.hom =
    yonedaEquiv.symm (f.app n k) ▷ M.obj ≫ φ.hom
  rw [← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]

theorem tensorHomEquiv_symm_naturality_right (K : SSet.{u}) {M N Z : MarkedOver S ι}
    (φ : tensor K M ⟶ N) (h : N ⟶ Z) :
    (tensorHomEquiv K M Z).symm (φ ≫ h) =
      (tensorHomEquiv K M N).symm φ ≫ mappingPostcomp M h := by
  ext n k
  exact (Category.assoc _ _ _).symm

theorem tensorHomEquiv_symm_naturality_mid (K : SSet.{u}) {L M N : MarkedOver S ι}
    (f : L ⟶ M) (φ : tensor K M ⟶ N) :
    (tensorHomEquiv K L N).symm ((tensorNat f).app K ≫ φ) =
      (tensorHomEquiv K M N).symm φ ≫ mappingPrecomp f N := by
  ext n k
  apply Hom.ext
  change yonedaEquiv.symm k ▷ L.obj ≫ K ◁ f.hom ≫ φ.hom =
    _ ◁ f.hom ≫ yonedaEquiv.symm k ▷ M.obj ≫ φ.hom
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]

theorem tensorHomEquiv_stdSimplex {M N : MarkedOver S ι} (n : SimplexCategory)
    (φ : (mapping M N).obj (op n)) :
    tensorHomEquiv (stdSimplex.obj n) M N (yonedaEquiv.symm φ) = mappingObjEquiv M N n φ := by
  rw [← Equiv.eq_symm_apply]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  symm
  change (tensorLeft M).map (yonedaEquiv.symm (yonedaEquiv (𝟙 _))) ≫
    mappingObjEquiv M N n φ = φ
  rw [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

def mappingEval (M N : MarkedOver S ι) : tensor (mapping M N) M ⟶ N :=
  tensorHomEquiv (mapping M N) M N (𝟙 _)

def mappingToFun (M N : MarkedOver S ι) : mapping M N ⟶ (ihom M.obj).obj N.obj :=
  MonoidalClosed.curry ((β_ M.obj (mapping M N)).hom ≫ (mappingEval M N).hom)

theorem mono_mappingToFun (M N : MarkedOver S ι) : Mono (mappingToFun M N) := by
  constructor
  intro T f g hfg
  rw [mappingToFun, ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    at hfg
  have h := MonoidalClosed.curry_injective hfg
  rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_naturality_right, Category.assoc, Category.assoc] at h
  have h' : (tensorLeft M).map f ≫ mappingEval M N = (tensorLeft M).map g ≫ mappingEval M N :=
    Hom.ext ((Iso.cancel_iso_hom_left (β_ M.obj T) _ _).mp h)
  have hf := tensorHomEquiv_symm_naturality_left f (mappingEval M N)
  have hg := tensorHomEquiv_symm_naturality_left g (mappingEval M N)
  rw [mappingEval, Equiv.symm_apply_apply, Category.comp_id] at hf hg
  rw [mappingEval] at h'
  rw [← hf, ← hg]
  exact congrArg _ h'

theorem mappingToFun_comp_map_hom (M N : MarkedOver S ι) :
    mappingToFun M N ≫ (ihom M.obj).map N.hom =
      toUnit _ ≫ MonoidalClosed.curry (fst M.obj (𝟙_ _) ≫ M.hom) := by
  rw [mappingToFun, ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
    Category.assoc, (mappingEval M N).w]
  congr 1

end TensorHomEquiv

theorem mapping_vertex_isEmpty_of_funS_vertex :
    (𝟙 (Δ[1] : SSet.{0}) ≫ (markedΔ₁ true false).hom = (markedΔ₁ true true).hom) ∧
      IsEmpty ((mapping (markedΔ₁ true true) (markedΔ₁ true false)) _⦋0⦌) :=
  ⟨rfl, ⟨fun φ => isEmpty_hom_sharp_to_secondFlat.false ((homEquivVertex _ _).symm φ)⟩⟩

theorem isBifibered_sharpSelf (S : SSet.{0}) : (sharpSelf S).IsBifibered :=
  ⟨isBicartesianFibration_id S, (cartesianEdges_id S).symm, (cocartesianEdges_id S).symm⟩

theorem not_isBifibered_secondFlat : ¬ (markedΔ₁ true false).IsBifibered := by
  rintro ⟨-, -, h⟩
  have : ι₀₁ ∈ (markedΔ₁ true false).marked 1 := by
    rw [h]; change ι₀₁ ∈ cocartesianEdges (𝟙 _); simp [cocartesianEdges_id]
  exact ι₀₁_not_degenerate this

theorem not_isBifibered_firstFlat : ¬ (markedΔ₁ false true).IsBifibered := by
  rintro ⟨-, h, -⟩
  have : ι₀₁ ∈ (markedΔ₁ false true).marked 0 := by
    rw [h]; change ι₀₁ ∈ cartesianEdges (𝟙 _); simp [cartesianEdges_id]
  exact ι₀₁_not_degenerate this

theorem not_isBifibered_vertex₀ :
    ¬ IsBifibered (⟨Δ[0], vertex₀, fun _ => Set.univ, fun _ => Set.subset_univ _⟩ :
      DoublyMarkedOver (Δ[1] : SSet.{0})) :=
  fun h => not_isBicartesianFibration_vertex₀ h.1

theorem test_larger_not_bifibered :
    ¬ IsBifibered (⟨Δ[1], stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
      fun _ => Set.univ, fun _ => Set.subset_univ _⟩ : DoublyMarkedOver (Δ[0] : SSet.{0})) := by
  rintro ⟨-, h, -⟩
  exact edge_not_cartesian (h ▸ Set.mem_univ ι₀₁)

lemma degenerate_edge_eq (x : (Δ[2] : SSet.{0}) _⦋1⦌) (hx : x ∈ (Δ[2] : SSet.{0}).degenerate 1) :
    x 0 = x 1 := by
  have hx' : x ∈ ⋃ i : Fin 1, Set.range ((Δ[2] : SSet.{0}).σ i) := by
    rwa [← degenerate_eq_iUnion_range_σ]
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx'
  fin_cases i
  rfl

noncomputable def corrMarked (swap : Bool) : DoublyMarkedOver (Δ[1] : SSet.{0}) where
  obj := Δ[2]
  hom := pσ
  marked i := if (i = 0) = !swap then cartesianEdges pσ else cocartesianEdges pσ
  degenerate_subset i x hx := by
    split
    · exact cart_of x (Or.inl (degenerate_edge_eq x hx))
    · exact cocart_of x (Or.inl (degenerate_edge_eq x hx))

theorem isBifibered_corrMarked : (corrMarked false).IsBifibered :=
  ⟨test_correspondence, rfl, rfl⟩

theorem not_isBifibered_corrMarked_swap : ¬ (corrMarked true).IsBifibered := by
  rintro ⟨-, h, -⟩
  have : e₀₂ ∈ (corrMarked true).marked 0 := by
    rw [h]; exact e₀₂_mem_cartesianEdges
  exact e₀₂_not_mem_cocartesianEdges this

def emptyOver : DoublyMarkedOver (Δ[0] : SSet.{0}) :=
  ⟨emptySSet, const pt₀, fun _ => Set.univ, fun _ => Set.subset_univ _⟩

def emptyToPoint : emptyOver ⟶ sharpSelf (Δ[0] : SSet.{0}) :=
  ⟨const pt₀, by simp [emptyOver, sharpSelf], fun _ e _ => PEmpty.elim e⟩

lemma isBifibered_emptyOver : emptyOver.IsBifibered := by
  refine ⟨⟨⟨?_⟩, fun _ y _ => PEmpty.elim y, fun _ x _ => PEmpty.elim x⟩,
    Set.ext fun e => PEmpty.elim e, Set.ext fun e => PEmpty.elim e⟩
  rintro _ _ _ ⟨i, _, _⟩
  exact ⟨fun {f _} _ => PEmpty.elim (f.app _ (horn.const _ i 0 (op ⦋0⦌)))⟩

theorem isBicartesianEquivalence_id {S : SSet.{0}} (M : DoublyMarkedOver S) :
    IsBicartesianEquivalence (𝟙 M) := by
  intro Z _
  have heq : mappingPrecomp (𝟙 M) Z = 𝟙 _ := by
    ext n φ
    apply Hom.ext
    change (stdSimplex.obj n.unop ◁ 𝟙 M.obj) ≫ (φ : tensor _ M ⟶ Z).hom = _
    simp
    exact Category.id_comp _
  refine ⟨𝟙 _, ?_, ?_⟩ <;> rw [heq, Category.comp_id] <;>
    exact ⟨RelativeMorphism.Homotopy.refl _⟩

theorem not_isBicartesianEquivalence_emptyToPoint :
    ¬ IsBicartesianEquivalence emptyToPoint := by
  intro h
  obtain ⟨g, -, -⟩ := h emptyOver isBifibered_emptyOver
  let φ : (mapping emptyOver emptyOver).obj (op ⦋0⦌) :=
    (⟨snd _ _, rfl, fun _ _ h => h⟩ : tensor Δ[0] emptyOver ⟶ emptyOver)
  let ψ : tensor Δ[0] (sharpSelf _) ⟶ emptyOver := g.app _ φ
  exact PEmpty.elim (ψ.hom.app _ ((lift (𝟙 Δ[0]) (𝟙 Δ[0])).app _ pt₀))

abbrev pr {S : SSet.{0}} (M : DoublyMarkedOver S) : tensor Δ[0] M ⟶ M := tensorProj Δ[0] M

def IsEdgeFromTo {S : SSet.{0}} {M N : DoublyMarkedOver S} (h : tensor Δ[1] M ⟶ N)
    (a b : M ⟶ N) : Prop :=
  (tensorLeft M).map (stdSimplex.map (SimplexCategory.δ 1)) ≫ h = pr M ≫ a ∧
    (tensorLeft M).map (stdSimplex.map (SimplexCategory.δ 0)) ≫ h = pr M ≫ b

lemma tensorNat_comp_app {S K : SSet.{0}} {M N P Z : DoublyMarkedOver S} (f : M ⟶ N)
    (g : N ⟶ P) (φ : tensor K P ⟶ Z) :
    (tensorNat f).app K ≫ (tensorNat g).app K ≫ φ = (tensorNat (f ≫ g)).app K ≫ φ := by
  apply Hom.ext
  change K ◁ f.hom ≫ K ◁ g.hom ≫ φ.hom = K ◁ (f.hom ≫ g.hom) ≫ φ.hom
  rw [MonoidalCategory.whiskerLeft_comp_assoc]

lemma mappingPrecomp_comp {S : SSet.{0}} {M N P : DoublyMarkedOver S} (f : M ⟶ N) (g : N ⟶ P)
    (Z : DoublyMarkedOver S) :
    mappingPrecomp g Z ≫ mappingPrecomp f Z = mappingPrecomp (f ≫ g) Z := by
  ext n φ
  exact tensorNat_comp_app (K := stdSimplex.obj n.unop) f g φ

lemma tensorGraph_edge_comp {S K : SSet.{0}} {M Z : DoublyMarkedOver S} {L : SSet.{0}}
    (h : tensor L M ⟶ M) (a : M ⟶ M) (θ : K ⟶ L)
    (hθ : (tensorLeft M).map θ ≫ h = tensorProj K M ≫ a) (φ : tensor K M ⟶ Z) :
    tensorGraph ((tensorLeft M).map θ ≫ h) ≫ φ = (tensorNat a).app K ≫ φ := by
  have hv : θ ▷ M.obj ≫ h.hom = snd _ _ ≫ a.hom := congrArg Hom.hom hθ
  apply Hom.ext
  change lift (fst _ _) (θ ▷ M.obj ≫ h.hom) ≫ φ.hom = K ◁ a.hom ≫ φ.hom
  rw [hv]
  congr 1

noncomputable def htpy {S : SSet.{0}} {M : DoublyMarkedOver S} (h : tensor Δ[1] M ⟶ M)
    (Z : DoublyMarkedOver S) : mapping M Z ⊗ Δ[1] ⟶ mapping M Z :=
  lift (snd _ _ ≫ yonedaEquiv.symm (h : (mapping M M) _⦋1⦌)) (fst _ _) ≫ mappingComp M M Z

lemma objEquiv_const_app {X : SSet.{0}} (n : ℕ) (v : Fin 2) (x : X _⦋n⦌) :
    stdSimplex.objEquiv ((const (stdSimplex.obj₀Equiv.{0}.symm v) :
      X ⟶ Δ[1]).app (op ⦋n⦌) x) =
      SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 - v) := by
  ext i : 3
  fin_cases v <;> rfl

lemma htpy_end {S : SSet.{0}} {M : DoublyMarkedOver S} (h : tensor Δ[1] M ⟶ M) (a : M ⟶ M)
    (Z : DoublyMarkedOver S) (v : Fin 2)
    (hv : (tensorLeft M).map (stdSimplex.map (SimplexCategory.δ (1 - v))) ≫ h = pr M ≫ a) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.{0}.symm v)) ≫ htpy h Z = mappingPrecomp a Z := by
  ext ⟨n⟩ φ
  induction n using SimplexCategory.rec with | _ n => ?_
  refine tensorGraph_edge_comp (K := Δ[n]) h a _ ?_ φ
  have hv' : stdSimplex.map (SimplexCategory.δ (1 - v)) ▷ M.obj ≫ h.hom = snd _ _ ≫ a.hom :=
    congrArg Hom.hom hv
  apply Hom.ext
  change stdSimplex.map (stdSimplex.objEquiv ((const (stdSimplex.obj₀Equiv.symm v) :
    mapping M Z ⟶ Δ[1]).app (op ⦋n⦌) φ)) ▷ M.obj ≫ h.hom = snd _ _ ≫ a.hom
  have e : stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 - v)) =
      stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
        stdSimplex.map (SimplexCategory.δ (1 - v)) :=
    stdSimplex.map_comp _ _
  rw [objEquiv_const_app, e, comp_whiskerRight, Category.assoc, hv', whiskerRight_snd_assoc]

lemma mappingPrecomp_id {S : SSet.{0}} (M Z : DoublyMarkedOver S) :
    mappingPrecomp (𝟙 M) Z = 𝟙 _ := by
  ext n φ
  apply Hom.ext
  change (stdSimplex.obj n.unop ◁ 𝟙 M.obj) ≫ (φ : tensor _ M ⟶ Z).hom = _
  simp
  exact Category.id_comp _

lemma homotopy_of_edge {S : SSet.{0}} {M : DoublyMarkedOver S} (h : tensor Δ[1] M ⟶ M)
    (a : M ⟶ M) (H : IsEdgeFromTo h a (𝟙 M)) (Z : DoublyMarkedOver S) :
    Nonempty (SSet.Homotopy (mappingPrecomp a Z) (𝟙 _)) :=
  ⟨{ h := htpy h Z
     h₀ := htpy_end h a Z 0 H.1
     h₁ := (htpy_end h (𝟙 M) Z 1 H.2).trans (mappingPrecomp_id M Z)
     rel := by
       ext _ ⟨⟨x, hx⟩, _⟩
       simp at hx }⟩

theorem test_homotopyInverse {S : SSet.{0}} {X Y : DoublyMarkedOver S}
    (_hX : X.IsBifibered) (_hY : Y.IsBifibered) (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : tensor Δ[1] X ⟶ X) (e₁ : IsEdgeFromTo h₁ (f ≫ g) (𝟙 X))
    (h₂ : tensor Δ[1] Y ⟶ Y) (e₂ : IsEdgeFromTo h₂ (g ≫ f) (𝟙 Y)) :
    IsBicartesianEquivalence f := by
  intro Z _
  refine ⟨mappingPrecomp g Z, ?_, ?_⟩
  · rw [mappingPrecomp_comp]
    exact homotopy_of_edge h₂ (g ≫ f) e₂ Z
  · rw [mappingPrecomp_comp]
    exact homotopy_of_edge h₁ (f ≫ g) e₁ Z

noncomputable abbrev trivAug (X : SSet.{0}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation (Type)).obj X)

noncomputable abbrev coneF (K : SSet.{0}) :=
  (MonoidalCategory.externalProductBifunctor AugmentedSimplexCategoryᵒᵖ
    AugmentedSimplexCategoryᵒᵖ Type).obj (trivAug Δ[0], trivAug K)

noncomputable abbrev coneL := MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ

noncomputable def star : ⊤_ Type := terminal.from PUnit PUnit.unit

lemma star_eq (t : ⊤_ Type) : t = star := Subsingleton.elim _ _

section Cone

variable (K : SSet.{0})

noncomputable def conePoint : (leftCone K) _⦋0⦌ :=
  ((coneL.lanUnit.app (coneF K)).app (op (WithInitial.of ⦋0⦌), op WithInitial.star) : _) (pt₀, star)

noncomputable def coneBase (y : K _⦋0⦌) : (leftCone K) _⦋0⦌ :=
  ((coneL.lanUnit.app (coneF K)).app (op WithInitial.star, op (WithInitial.of ⦋0⦌)) : _) (star, y)

noncomputable def coneEdge (y : K _⦋0⦌) : (leftCone K) _⦋1⦌ :=
  ((coneL.lanUnit.app (coneF K)).app (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌)) : _)
    (pt₀, y)

lemma coneEdge_δ_one (y : K _⦋0⦌) : (leftCone K).δ 1 (coneEdge K y) = conePoint K := by
  let φ : ((op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌)) :
      AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) ⟶
      (op (WithInitial.of ⦋0⦌), op WithInitial.star) :=
    (𝟙 _, (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op)
  have h := NatTrans.naturality_apply (coneL.lanUnit.app (coneF K)) φ
    ((pt₀, y) : (coneF K).obj (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌)))
  have hφ : coneL.map φ = (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ 1)).op := by
    apply Quiver.Hom.unop_inj
    change (_ : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 1
    ext i
    fin_cases i
    rfl
  change ((coneL.lan.obj (coneF K)).map
    (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ 1)).op) (coneEdge K y) = _
  rw [← hφ]
  refine h.symm.trans ?_
  unfold conePoint
  congr 2
  exact Prod.ext (stdSimplex.ext _ _ fun j => (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    (star_eq _)

lemma coneEdge_δ_zero (y : K _⦋0⦌) : (leftCone K).δ 0 (coneEdge K y) = coneBase K y := by
  let φ : ((op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌)) :
      AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) ⟶
      (op WithInitial.star, op (WithInitial.of ⦋0⦌)) :=
    ((WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op, 𝟙 _)
  have h := NatTrans.naturality_apply (coneL.lanUnit.app (coneF K)) φ
    ((pt₀, y) : (coneF K).obj (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌)))
  have hφ : coneL.map φ = (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ 0)).op := by
    apply Quiver.Hom.unop_inj
    change (_ : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 0
    ext i
    fin_cases i
    rfl
  change ((coneL.lan.obj (coneF K)).map
    (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ 0)).op) (coneEdge K y) = _
  rw [← hφ]
  refine h.symm.trans ?_
  unfold coneBase
  congr 2
  exact Prod.ext (star_eq _)
    (by exact Functor.map_id_apply (trivAug K) (op (WithInitial.of ⦋0⦌)) (y : K _⦋0⦌))

end Cone

theorem isEmpty_index_of_empty (P : CategoricalPattern emptySSet) : IsEmpty P.Index :=
  ⟨fun α => PEmpty.elim ((P.diagram α).app _ (conePoint (P.diagramBase α)))⟩

theorem exists_markedEdge_from_conePoint {S : SSet.{0}} (P : CategoricalPattern S)
    (α : P.Index) (y : P.diagramBase α _⦋0⦌) :
    ∃ e ∈ P.markedEdges, S.δ 1 e = (P.diagram α).app _ (conePoint _) ∧
      S.δ 0 e = (P.diagram α).app _ (coneBase _ y) :=
  ⟨_, P.diagram_edge_mem α (coneEdge _ y),
    by rw [← coneEdge_δ_one, SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply],
    by rw [← coneEdge_δ_zero, SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply]⟩

theorem not_conePoint_one (P : CategoricalPattern (Δ[1] : SSet.{0})) (α : P.Index)
    (y : P.diagramBase α _⦋0⦌) :
    ¬ ((P.diagram α).app _ (conePoint _) = stdSimplex.const 1 1 _ ∧
      (P.diagram α).app _ (coneBase _ y) = stdSimplex.const 1 0 _) := by
  rintro ⟨h1, h0⟩
  obtain ⟨e, -, he1, he0⟩ := exists_markedEdge_from_conePoint P α y
  have a : e 0 = 1 := congrArg (fun v => v 0) (he1.trans h1)
  have b : e 1 = 0 := congrArg (fun v => v 0) (he0.trans h0)
  have := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at this
  exact absurd this (by decide)

def edgePattern (S : SSet.{0}) (E : Set (S _⦋1⦌)) (hE : S.degenerate 1 ⊆ E) :
    CategoricalPattern S where
  markedEdges := E
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := hE
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := PEmpty
  diagramBase := PEmpty.elim
  diagram α := PEmpty.elim α
  diagram_edge_mem α := PEmpty.elim α
  diagram_triangle_mem α := PEmpty.elim α

theorem compatible_canonical {S : SSet.{0}} (M : MarkedOver S Unit) :
    (edgePattern S Set.univ (Set.subset_univ _)).compatible M :=
  fun _ _ => Set.mem_univ _

theorem not_compatible_minimal_sharp :
    ¬ (edgePattern Δ[1] _ subset_rfl).compatible
      ⟨Δ[1], 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩ :=
  fun h => ι₀₁_not_degenerate (h ι₀₁ (Set.mem_univ _))

theorem compatible_minimal_flat :
    (edgePattern Δ[1] _ subset_rfl).compatible
      ⟨Δ[1], 𝟙 _, fun _ => (Δ[1] : SSet.{0}).degenerate 1, fun _ => subset_rfl⟩ :=
  fun _ he => he

theorem mapping_edge_marked {S : SSet.{0}} {P : CategoricalPattern S} (X Y : P.MarkedOver)
    (φ : (CategoricalPattern.mapping X Y).obj (op ⦋1⦌)) (e : X.obj.obj _⦋1⦌)
    (he : e ∈ X.obj.marked ()) :
    (φ : tensor Δ[1] X.obj ⟶ Y.obj).hom.app _ ((ι₀₁, e) : (Δ[1] ⊗ X.obj.obj : SSet.{0}) _⦋1⦌) ∈
      Y.obj.marked () :=
  φ.map_mem () _ he

theorem mapping_vertex_of_hom {S : SSet.{0}} {P : CategoricalPattern S} (X Y : P.MarkedOver)
    (f : X ⟶ Y) : ∃ φ : (CategoricalPattern.mapping X Y).obj (op ⦋0⦌),
      (φ : tensor Δ[0] X.obj ⟶ Y.obj).hom = snd _ _ ≫ f.hom.hom :=
  ⟨(⟨snd _ _ ≫ f.hom.hom, (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) f.hom.w),
      fun _ _ h => f.hom.map_mem () _ h⟩ :
    tensor Δ[0] X.obj ⟶ Y.obj), rfl⟩

theorem pattern_sHom_eq_mapping {S : SSet.{0}} {P : CategoricalPattern S} (X Y : P.MarkedOver) :
    SimplicialCategory.sHom X Y = CategoricalPattern.mapping X Y :=
  rfl

end SSet.BicartesianSanity

namespace SSet.BicartesianSanity

open SSet SSet.MarkedOver SSet.DoublyMarkedOver

variable {n m : ℕ} {i : Fin (n + 3)}

def e₀₁ : (Δ[2] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 2 0 1 (by decide)

lemma e₀₁_not_degenerate : e₀₁ ∉ (Δ[2] : SSet.{0}).degenerate 1 :=
  fun h => absurd (degenerate_edge_eq e₀₁ h) (by decide)

lemma e₀₂_not_degenerate : e₀₂ ∉ (Δ[2] : SSet.{0}).degenerate 1 :=
  fun h => absurd (degenerate_edge_eq e₀₂ h) (by decide)

theorem adjunctionCorrespondence : IsBicartesianFibration pσ :=
  test_correspondence

def IsCartesianFibrant {S : SSet.{0}} (M : MarkedOver S Unit) : Prop :=
  InnerFibration M.hom ∧
    (∀ (f : S _⦋1⦌) (y : M.obj _⦋0⦌), M.hom.app _ y = S.δ 0 f →
      ∃ e ∈ cartesianEdges M.hom, M.obj.δ 0 e = y ∧ M.hom.app _ e = f) ∧
    M.marked () = cartesianEdges M.hom

def IsCocartesianFibrant {S : SSet.{0}} (M : MarkedOver S Unit) : Prop :=
  InnerFibration M.hom ∧
    (∀ (f : S _⦋1⦌) (x : M.obj _⦋0⦌), M.hom.app _ x = S.δ 1 f →
      ∃ e ∈ cocartesianEdges M.hom, M.obj.δ 1 e = x ∧ M.hom.app _ e = f) ∧
    M.marked () = cocartesianEdges M.hom

theorem isBifibered_iff_fibrant {S : SSet.{0}} (X : DoublyMarkedOver S) :
    X.IsBifibered ↔ IsCartesianFibrant (forgetCartesian.obj X) ∧
      IsCocartesianFibrant (forgetCocartesian.obj X) := by
  constructor
  · rintro ⟨h, h0, h1⟩
    exact ⟨⟨h.innerFibration, h.exists_cartesian, h0⟩,
      ⟨h.innerFibration, h.exists_cocartesian, h1⟩⟩
  · rintro ⟨⟨hi, hc, h0⟩, ⟨-, hcc, h1⟩⟩
    exact ⟨⟨hi, hc, hcc⟩, h0, h1⟩

theorem adjunctionCorrespondence_fibrant :
    IsCartesianFibrant (forgetCartesian.obj (corrMarked false)) ∧
      IsCocartesianFibrant (forgetCocartesian.obj (corrMarked false)) :=
  (isBifibered_iff_fibrant _).1 ⟨adjunctionCorrespondence, rfl, rfl⟩

theorem adjunctionCorrespondence_separation :
    cartesianEdges pσ ≠ cocartesianEdges pσ ∧
      cartesianEdges (𝟙 (Δ[1] : SSet.{0})) = cocartesianEdges (𝟙 (Δ[1] : SSet.{0})) ∧
      (e₀₁ ∈ cocartesianEdges pσ ∧ e₀₁ ∉ (Δ[2] : SSet.{0}).degenerate 1) ∧
      ¬ IsBicartesianFibration vertex₀ :=
  ⟨fun h => e₀₂_not_mem_cocartesianEdges (h ▸ e₀₂_mem_cartesianEdges),
    (cartesianEdges_id _).trans (cocartesianEdges_id _).symm,
    ⟨cocart_of _ (Or.inr rfl), e₀₁_not_degenerate⟩, not_isBicartesianFibration_vertex₀⟩

lemma app_δ {A B : SSet.{0}} (p : A ⟶ B) (k : Fin 2) (e : A _⦋1⦌) :
    p.app _ (A.δ k e) = B.δ k (p.app _ e) :=
  NatTrans.naturality_apply p _ e

lemma yonedaEquiv_symm_app_ι₀₁ {A : SSet.{0}} (e : A _⦋1⦌) :
    (yonedaEquiv.symm e).app _ ι₀₁ = e :=
  yonedaEquiv_symm_app_id e

lemma horn_vertex_app {A : SSet.{0}} {i : Fin 3} (σ : (Λ[2, i] : SSet.{0}) ⟶ A) (a b : Fin 3)
    (hab : a ≤ b) (H : Finset.card {i, a, b} ≤ 2) :
    σ.app _ (hv (n := 0) i a) = A.δ 1 (σ.app _ (horn.edge _ i a b hab H)) ∧
      σ.app _ (hv (n := 0) i b) = A.δ 0 (σ.app _ (horn.edge _ i a b hab H)) := by
  have ha : hv (n := 0) i a = (Λ[2, i] : SSet.{0}).δ 1 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  have hb : hv (n := 0) i b = (Λ[2, i] : SSet.{0}).δ 0 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  exact ⟨by rw [ha]; exact NatTrans.naturality_apply σ _ _,
    by rw [hb]; exact NatTrans.naturality_apply σ _ _⟩

lemma lift_edge_vertex {A : SSet.{0}} {i : Fin 3} {σ : (Λ[2, i] : SSet.{0}) ⟶ A}
    {l : (Δ[2] : SSet.{0}) ⟶ A} (hl : Λ[2, i].ι ≫ l = σ) (a b : Fin 3) (hab : a ≤ b) :
    A.δ 1 (l.app _ (stdSimplex.edge 2 a b hab)) = σ.app _ (hv (n := 0) i a) ∧
      A.δ 0 (l.app _ (stdSimplex.edge 2 a b hab)) = σ.app _ (hv (n := 0) i b) := by
  have ha : (Δ[2] : SSet.{0}).δ 1 (stdSimplex.edge 2 a b hab) =
      Λ[2, i].ι.app _ (hv (n := 0) i a) := vertex_ext rfl
  have hb : (Δ[2] : SSet.{0}).δ 0 (stdSimplex.edge 2 a b hab) =
      Λ[2, i].ι.app _ (hv (n := 0) i b) := vertex_ext rfl
  rw [← hl, ← app_δ, ← app_δ, ha, hb]
  exact ⟨rfl, rfl⟩

lemma exists_fill {A : SSet.{0}} {p : A ⟶ Δ[1]} {i : Fin 3} (σ : (Λ[2, i] : SSet.{0}) ⟶ A)
    (τ : (Δ[2] : SSet.{0}) ⟶ Δ[1])
    (hσ : ∀ j, vert p (σ.app _ (hv (n := 0) i j)) = yonedaEquiv τ j)
    (hlift : ∀ sq : CommSq σ Λ[2, i].ι p τ, sq.HasLift) :
    ∃ l : (Δ[2] : SSet.{0}) ⟶ A, Λ[2, i].ι ≫ l = σ := by
  have sq : CommSq σ Λ[2, i].ι p τ := ⟨hom_ext_vert fun v => by
    rw [horn_vertex_eq v]
    have h : Λ[2, i].ι.app _ (hv (n := 0) i (v.1 0)) = stdSimplex.const 2 (v.1 0) _ :=
      vertex_ext rfl
    rw [← vert_comp, ← vert_comp, h, vert_std]
    exact hσ _⟩
  obtain ⟨⟨l⟩⟩ := hlift sq
  exact ⟨l.l, l.fac_left⟩

noncomputable abbrev triΔ₁ (a b c : Fin 2) (hab : a ≤ b) (hbc : b ≤ c) :
    (Δ[2] : SSet.{0}) ⟶ Δ[1] :=
  yonedaEquiv.symm (stdSimplex.triangle (n := 1) a b c hab hbc)

lemma cocartesian_factor {A : SSet.{0}} {p : A ⟶ Δ[1]} {e f : A _⦋1⦌}
    (he : e ∈ cocartesianEdges p) (hf : A.δ 1 f = A.δ 1 e) (h0 : vert p (A.δ 1 e) = 0)
    (h1 : vert p (A.δ 0 e) = 1) (h2 : vert p (A.δ 0 f) = 1) :
    ∃ g : A _⦋1⦌, A.δ 1 g = A.δ 0 e ∧ A.δ 0 g = A.δ 0 f := by
  have w : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm f := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hf]
  let σ := horn₂₀.isPushout.desc _ _ w
  have he' : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = e := by
    have : horn.edge 2 0 0 1 (Fin.zero_le _) (by decide) = horn₂₀.ι₀₁.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₀.ι₀₁ ≫ σ).app _ ι₀₁ = e
    rw [IsPushout.inl_desc, yonedaEquiv_symm_app_ι₀₁]
  have hf' : σ.app _ (horn.edge 2 0 0 2 (Fin.zero_le _) (by decide)) = f := by
    have : horn.edge 2 0 0 2 (Fin.zero_le _) (by decide) = horn₂₀.ι₀₂.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₀.ι₀₂ ≫ σ).app _ ι₀₁ = f
    rw [IsPushout.inr_desc, yonedaEquiv_symm_app_ι₀₁]
  obtain ⟨a0, a1⟩ := horn_vertex_app σ 0 1 (Fin.zero_le _) (by decide)
  obtain ⟨-, a2⟩ := horn_vertex_app σ 0 2 (Fin.zero_le _) (by decide)
  rw [he'] at a0 a1
  rw [hf'] at a2
  obtain ⟨l, hl⟩ := exists_fill (p := p) σ (triΔ₁ 0 1 1 (by decide) le_rfl) (fun j => by
    rw [Equiv.apply_symm_apply]
    fin_cases j
    · change vert p (σ.app _ (hv (n := 0) 0 0)) = 0
      rw [a0, h0]
    · change vert p (σ.app _ (hv (n := 0) 0 1)) = 1
      rw [a1, h1]
    · change vert p (σ.app _ (hv (n := 0) 0 2)) = 1
      rw [a2, h2]) (he 0 σ _ he')
  obtain ⟨b1, b2⟩ := lift_edge_vertex hl 1 2 (by decide)
  exact ⟨_, b1.trans a1, b2.trans a2⟩

lemma cartesian_factor {A : SSet.{0}} {p : A ⟶ Δ[1]} {e f : A _⦋1⦌}
    (he : e ∈ cartesianEdges p) (hf : A.δ 0 f = A.δ 0 e) (h0 : vert p (A.δ 1 f) = 0)
    (h1 : vert p (A.δ 1 e) = 0) (h2 : vert p (A.δ 0 e) = 1) :
    ∃ g : A _⦋1⦌, A.δ 1 g = A.δ 1 f ∧ A.δ 0 g = A.δ 1 e := by
  have w : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm f =
      stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hf]
  let σ := horn₂₂.isPushout.desc _ _ w
  have he' : σ.app _ (horn.edge 2 2 1 2 (by decide) (by decide)) = e := by
    have : horn.edge 2 2 1 2 (by decide) (by decide) = horn₂₂.ι₁₂.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₂.ι₁₂ ≫ σ).app _ ι₀₁ = e
    rw [IsPushout.inr_desc, yonedaEquiv_symm_app_ι₀₁]
  have hf' : σ.app _ (horn.edge 2 2 0 2 (Fin.zero_le _) (by decide)) = f := by
    have : horn.edge 2 2 0 2 (Fin.zero_le _) (by decide) = horn₂₂.ι₀₂.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₂.ι₀₂ ≫ σ).app _ ι₀₁ = f
    rw [IsPushout.inl_desc, yonedaEquiv_symm_app_ι₀₁]
  obtain ⟨a0, a2⟩ := horn_vertex_app σ 0 2 (Fin.zero_le _) (by decide)
  obtain ⟨a1, -⟩ := horn_vertex_app σ 1 2 (by decide) (by decide)
  rw [hf'] at a0 a2
  rw [he'] at a1
  obtain ⟨l, hl⟩ := exists_fill (p := p) σ (triΔ₁ 0 0 1 le_rfl (by decide)) (fun j => by
    rw [Equiv.apply_symm_apply]
    fin_cases j
    · change vert p (σ.app _ (hv (n := 0) 2 0)) = 0
      rw [a0, h0]
    · change vert p (σ.app _ (hv (n := 0) 2 1)) = 0
      rw [a1, h1]
    · change vert p (σ.app _ (hv (n := 0) 2 2)) = 1
      rw [a2, hf, h2]) (he 0 σ _ he')
  obtain ⟨b0, b1⟩ := lift_edge_vertex hl 0 1 (by decide)
  exact ⟨_, b0.trans a0, b1.trans a1⟩

lemma inner_compose {A : SSet.{0}} {p : A ⟶ Δ[1]} (hp : InnerFibration p) {e g : A _⦋1⦌}
    (hc : A.δ 0 e = A.δ 1 g) {a b c : Fin 2} (ha : vert p (A.δ 1 e) = a)
    (hb : vert p (A.δ 0 e) = b) (hc' : vert p (A.δ 0 g) = c) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ f : A _⦋1⦌, A.δ 1 f = A.δ 1 e ∧ A.δ 0 f = A.δ 0 g := by
  have w : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm g := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hc]
  let σ := horn₂₁.isPushout.desc _ _ w
  have he' : σ.app _ (horn.edge 2 1 0 1 (Fin.zero_le _) (by decide)) = e := by
    have : horn.edge 2 1 0 1 (Fin.zero_le _) (by decide) = horn₂₁.ι₀₁.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₁.ι₀₁ ≫ σ).app _ ι₀₁ = e
    rw [IsPushout.inl_desc, yonedaEquiv_symm_app_ι₀₁]
  have hg' : σ.app _ (horn.edge 2 1 1 2 (by decide) (by decide)) = g := by
    have : horn.edge 2 1 1 2 (by decide) (by decide) = horn₂₁.ι₁₂.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₁.ι₁₂ ≫ σ).app _ ι₀₁ = g
    rw [IsPushout.inr_desc, yonedaEquiv_symm_app_ι₀₁]
  obtain ⟨a0, a1⟩ := horn_vertex_app σ 0 1 (Fin.zero_le _) (by decide)
  obtain ⟨-, a2⟩ := horn_vertex_app σ 1 2 (by decide) (by decide)
  rw [he'] at a0 a1
  rw [hg'] at a2
  obtain ⟨l, hl⟩ := exists_fill (p := p) σ (triΔ₁ a b c hab hbc) (fun j => by
    rw [Equiv.apply_symm_apply]
    fin_cases j
    · change vert p (σ.app _ (hv (n := 0) 1 0)) = a
      rw [a0, ha]
    · change vert p (σ.app _ (hv (n := 0) 1 1)) = b
      rw [a1, hb]
    · change vert p (σ.app _ (hv (n := 0) 1 2)) = c
      rw [a2, hc']) (fun sq => (hp.mem _ (horn_ι_mem_innerHornInclusions (n := 2) (i := 1)
        (by decide) (by decide))).sq_hasLift sq)
  obtain ⟨b0, b2⟩ := lift_edge_vertex hl 0 2 (by decide)
  exact ⟨_, b0.trans a0, b2.trans a2⟩

theorem adjunction_of_bicartesian {A : SSet.{0}} {p : A ⟶ Δ[1]} (h : IsBicartesianFibration p)
    (x y : A _⦋0⦌) (hx : p.app _ x = (Δ[1] : SSet.{0}).δ 1 ι₀₁)
    (hy : p.app _ y = (Δ[1] : SSet.{0}).δ 0 ι₀₁) :
    ∃ e ∈ cocartesianEdges p, ∃ e' ∈ cartesianEdges p,
      A.δ 1 e = x ∧ p.app _ e = ι₀₁ ∧ A.δ 0 e' = y ∧ p.app _ e' = ι₀₁ ∧
      ((∃ f : A _⦋1⦌, A.δ 1 f = x ∧ A.δ 0 f = y) ↔
        ∃ g : A _⦋1⦌, A.δ 1 g = A.δ 0 e ∧ A.δ 0 g = y) ∧
      ((∃ f : A _⦋1⦌, A.δ 1 f = x ∧ A.δ 0 f = y) ↔
        ∃ g : A _⦋1⦌, A.δ 1 g = x ∧ A.δ 0 g = A.δ 1 e') := by
  obtain ⟨e, he, he1, hpe⟩ := h.exists_cocartesian ι₀₁ x hx
  obtain ⟨e', he', he'0, hpe'⟩ := h.exists_cartesian ι₀₁ y hy
  have vx : vert p x = 0 := by unfold vert; rw [hx]; rfl
  have vy : vert p y = 1 := by unfold vert; rw [hy]; rfl
  have vFx : vert p (A.δ 0 e) = 1 := by unfold vert; rw [app_δ, hpe]; rfl
  have vGy : vert p (A.δ 1 e') = 0 := by unfold vert; rw [app_δ, hpe']; rfl
  have vx' : vert p (A.δ 1 e) = 0 := by rw [he1, vx]
  have vy' : vert p (A.δ 0 e') = 1 := by rw [he'0, vy]
  refine ⟨e, he, e', he', he1, hpe, he'0, hpe', ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf1, hf0⟩
    obtain ⟨g, hg1, hg0⟩ := cocartesian_factor he (hf1.trans he1.symm) vx' vFx
      (by rw [hf0, vy])
    exact ⟨g, hg1, hg0.trans hf0⟩
  · rintro ⟨g, hg1, hg0⟩
    obtain ⟨f, hf1, hf0⟩ := inner_compose h.innerFibration hg1.symm vx' vFx
      (by rw [hg0, vy]) (Fin.zero_le _) le_rfl
    exact ⟨f, hf1.trans he1, hf0.trans hg0⟩
  · rintro ⟨f, hf1, hf0⟩
    obtain ⟨g, hg1, hg0⟩ := cartesian_factor he' (hf0.trans he'0.symm) (by rw [hf1, vx]) vGy
      vy'
    exact ⟨g, hg1.trans hf1, hg0⟩
  · rintro ⟨g, hg1, hg0⟩
    obtain ⟨f, hf1, hf0⟩ := inner_compose h.innerFibration hg0 (by rw [hg1, vx])
      (by rw [hg0, vGy]) vy' le_rfl (Fin.zero_le _)
    exact ⟨f, hf1.trans hg1, hf0.trans he'0⟩

theorem adjunctionCorrespondence_adjunction :
    (∀ e ∈ cocartesianEdges pσ, pσ.app _ e = ι₀₁ →
      (Δ[2] : SSet.{0}).δ 1 e = stdSimplex.const 2 0 _ →
        (Δ[2] : SSet.{0}).δ 0 e = stdSimplex.const 2 1 _) ∧
    ∀ x y : (Δ[2] : SSet.{0}) _⦋0⦌, pσ.app _ x = (Δ[1] : SSet.{0}).δ 1 ι₀₁ →
      pσ.app _ y = (Δ[1] : SSet.{0}).δ 0 ι₀₁ →
      ∃ e ∈ cocartesianEdges pσ, ∃ e' ∈ cartesianEdges pσ,
        (Δ[2] : SSet.{0}).δ 1 e = x ∧ pσ.app _ e = ι₀₁ ∧ (Δ[2] : SSet.{0}).δ 0 e' = y ∧
        pσ.app _ e' = ι₀₁ ∧
        ((∃ f : (Δ[2] : SSet.{0}) _⦋1⦌, (Δ[2] : SSet.{0}).δ 1 f = x ∧
            (Δ[2] : SSet.{0}).δ 0 f = y) ↔
          ∃ g : (Δ[2] : SSet.{0}) _⦋1⦌, (Δ[2] : SSet.{0}).δ 1 g = (Δ[2] : SSet.{0}).δ 0 e ∧
            (Δ[2] : SSet.{0}).δ 0 g = y) ∧
        ((∃ f : (Δ[2] : SSet.{0}) _⦋1⦌, (Δ[2] : SSet.{0}).δ 1 f = x ∧
            (Δ[2] : SSet.{0}).δ 0 f = y) ↔
          ∃ g : (Δ[2] : SSet.{0}) _⦋1⦌, (Δ[2] : SSet.{0}).δ 1 g = x ∧
            (Δ[2] : SSet.{0}).δ 0 g = (Δ[2] : SSet.{0}).δ 1 e') := by
  refine ⟨fun e he hpe hsrc => ?_,
    fun x y hx hy => adjunction_of_bicartesian adjunctionCorrespondence x y hx hy⟩
  have h0 : e 0 = 0 := congrArg (fun v => v 0) hsrc
  have h1 : s₁ (e 1) = 1 := by
    have := congrArg (fun v => v 1) hpe
    rw [pσ_apply] at this
    exact this
  apply vertex_ext
  change e 1 = 1
  by_contra hne
  have h2 : e 1 = 2 := by
    revert h1 hne
    generalize e 1 = a
    revert a
    decide
  have : e = e₀₂ := stdSimplex.ext _ _ fun j => by
    fin_cases j
    exacts [h0, h2]
  exact e₀₂_not_mem_cocartesianEdges (this ▸ he)

noncomputable abbrev pr₂ : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1] := snd _ _

lemma pr₂_hasLift {σ : (Λ[n + 2, i] : SSet.{0}) ⟶ (Δ[1] ⊗ Δ[1] : SSet.{0})}
    {τ : Δ[n + 2] ⟶ Δ[1]} (sq : CommSq σ Λ[n + 2, i].ι pr₂ τ)
    (hmono : Monotone fun j => vert (σ ≫ fst _ _) (hv i j)) : sq.HasLift := by
  have sq' : CommSq (σ ≫ fst _ _) Λ[n + 2, i].ι p₀ (τ ≫ p₀) := ⟨hom_ext_Δ₀ _ _⟩
  obtain ⟨⟨l⟩⟩ := hasLift_of_monotone sq' hmono
  refine ⟨⟨{ l := lift l.l τ, fac_left := ?_, fac_right := lift_snd _ _ }⟩⟩
  exact CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, l.fac_left])
    (by rw [Category.assoc, lift_snd, ← sq.w])

theorem innerFibration_pr₂ : InnerFibration pr₂ := by
  refine ⟨fun _ _ _ hf => ?_⟩
  obtain @⟨n, i, h0, hn⟩ := hf
  refine ⟨fun {σ τ} sq => pr₂_hasLift sq ?_⟩
  cases n with
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases i
    · exact absurd h0 (by decide)
    · fin_cases j
      · exact vert_le (σ ≫ fst _ _) 0 1 (by decide) (by decide)
      · exact vert_le (σ ≫ fst _ _) 1 2 (by decide) (by decide)
    · exact absurd hn (by decide)
  | succ k => exact monotone_of_three _

lemma pr₂_cart (e : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌) (he : e.1 0 = e.1 1) :
    e ∈ cartesianEdges pr₂ := by
  intro n σ τ hσ sq
  apply pr₂_hasLift sq
  cases n with
  | succ k => exact monotone_of_three _
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · obtain ⟨h1, h2⟩ := vert_edge (σ ≫ fst _ _) 1 2 (by decide) (by decide)
      have h02 := vert_le (σ ≫ fst _ _) 0 2 (by decide) (by decide)
      have hσ' : (σ ≫ fst _ _).app _ (horn.edge _ (Fin.last _) 1 2 (by decide) (by decide)) =
          e.1 := congrArg Prod.fst hσ
      rw [hσ'] at h1 h2
      change vert (σ ≫ fst _ _) (hv _ 0) ≤ vert (σ ≫ fst _ _) (hv _ 1)
      exact h02.trans_eq (h2.trans (he.symm.trans h1.symm))
    · exact vert_le (σ ≫ fst _ _) 1 2 (by decide) (by decide)

lemma pr₂_cocart (e : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌) (he : e.1 0 = e.1 1) :
    e ∈ cocartesianEdges pr₂ := by
  intro n σ τ hσ sq
  apply pr₂_hasLift sq
  cases n with
  | succ k => exact monotone_of_three _
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · exact vert_le (σ ≫ fst _ _) 0 1 (by decide) (by decide)
    · obtain ⟨h0, h1⟩ := vert_edge (σ ≫ fst _ _) 0 1 (by decide) (by decide)
      have h02 := vert_le (σ ≫ fst _ _) 0 2 (by decide) (by decide)
      have hσ' : (σ ≫ fst _ _).app _ (horn.edge _ 0 0 1 (by decide) (by decide)) = e.1 :=
        congrArg Prod.fst hσ
      rw [hσ'] at h0 h1
      change vert (σ ≫ fst _ _) (hv _ 1) ≤ vert (σ ≫ fst _ _) (hv _ 2)
      exact (h1.trans (he.symm.trans h0.symm)).trans_le h02

theorem squareCorrespondence : IsBicartesianFibration pr₂ :=
  { innerFibration := innerFibration_pr₂
    exists_cartesian f y hy := ⟨((Δ[1] : SSet.{0}).σ 0 y.1, f), pr₂_cart _ rfl,
      Prod.ext (δ_comp_σ_self_apply 0 y.1) hy.symm, rfl⟩
    exists_cocartesian f x hx := ⟨((Δ[1] : SSet.{0}).σ 0 x.1, f), pr₂_cocart _ rfl,
      Prod.ext (δ_comp_σ_succ_apply 0 x.1) hx.symm, rfl⟩ }

noncomputable def sqv (a b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋0⦌ :=
  (stdSimplex.const 1 a _, stdSimplex.const 1 b _)

theorem squareCorrespondence_adjunction :
    (∀ x y : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋0⦌, pr₂.app _ x = (Δ[1] : SSet.{0}).δ 1 ι₀₁ →
      pr₂.app _ y = (Δ[1] : SSet.{0}).δ 0 ι₀₁ →
      ∃ e ∈ cocartesianEdges pr₂, ∃ e' ∈ cartesianEdges pr₂,
        (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 e = x ∧ pr₂.app _ e = ι₀₁ ∧
        (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 e' = y ∧ pr₂.app _ e' = ι₀₁ ∧
        ((∃ f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 f = x ∧
            (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 f = y) ↔
          ∃ g : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌,
            (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 g = (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 e ∧
            (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 g = y) ∧
        ((∃ f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 f = x ∧
            (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 f = y) ↔
          ∃ g : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 g = x ∧
            (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 g = (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 e')) ∧
    (¬ ∃ f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 f = sqv 1 0 ∧
      (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 f = sqv 0 1) ∧
    pr₂.app _ (sqv 1 0) = (Δ[1] : SSet.{0}).δ 1 ι₀₁ ∧
    pr₂.app _ (sqv 0 1) = (Δ[1] : SSet.{0}).δ 0 ι₀₁ ∧
    ∃ f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 f = sqv 0 0 ∧
      (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 f = sqv 0 1 := by
  refine ⟨fun x y hx hy => adjunction_of_bicartesian squareCorrespondence x y hx hy,
    fun ⟨f, h1, h0⟩ => ?_, vertex_ext rfl, vertex_ext rfl,
    ⟨(stdSimplex.edge 1 0 0 le_rfl, ι₀₁), Prod.ext (vertex_ext rfl) (vertex_ext rfl),
      Prod.ext (vertex_ext rfl) (vertex_ext rfl)⟩⟩
  have a : f.1 0 = 1 := congrArg (fun v => v.1 0) h1
  have b : f.1 1 = 0 := congrArg (fun v => v.1 0) h0
  have : f.1 0 ≤ f.1 1 := stdSimplex.monotone_apply f.1 (show (0 : Fin 2) ≤ 1 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

theorem squareCorrespondence_separation :
    (∀ x y : (Δ[2] : SSet.{0}) _⦋0⦌, pσ.app _ x = (Δ[1] : SSet.{0}).δ 1 ι₀₁ →
      ∃ f : (Δ[2] : SSet.{0}) _⦋1⦌, (Δ[2] : SSet.{0}).δ 1 f = x ∧ (Δ[2] : SSet.{0}).δ 0 f = y) ∧
    (∃ x y : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋0⦌, pr₂.app _ x = (Δ[1] : SSet.{0}).δ 1 ι₀₁ ∧
      pr₂.app _ y = (Δ[1] : SSet.{0}).δ 0 ι₀₁ ∧
      ¬ ∃ f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 f = x ∧
        (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 f = y) ∧
    ¬ IsBicartesianFibration vertex₀ := by
  refine ⟨fun x y hx => ?_, ⟨sqv 1 0, sqv 0 1, squareCorrespondence_adjunction.2.2.1,
    squareCorrespondence_adjunction.2.2.2.1, squareCorrespondence_adjunction.2.1⟩,
    not_isBicartesianFibration_vertex₀⟩
  have hx' : s₁ (x 0) = 0 := (vert_pσ x).symm.trans (congrArg (fun v => v 0) hx)
  have hx0 : x 0 = 0 := by
    revert hx'
    generalize x 0 = a
    revert a
    decide
  exact ⟨stdSimplex.edge 2 0 (y 0) (Fin.zero_le _), vertex_ext hx0.symm, vertex_ext rfl⟩

abbrev CorrPt : Type := {p : Fin 2 × Fin 3 // p ≠ (0, 2)}

abbrev corrNerve : SSet.{0} where
  obj n := Fin (n.unop.len + 1) →o CorrPt
  map f := TypeCat.ofHom fun x => x.comp f.unop.toOrderHom

def corrFst : CorrPt →o Fin 2 := ⟨fun p => p.1.1, fun _ _ h => h.1⟩

noncomputable def corrProj : corrNerve ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun x => stdSimplex.objMk (corrFst.comp x)

def cpv {A : SSet.{0}} (f : A ⟶ corrNerve) (x : A _⦋0⦌) : CorrPt :=
  (f.app _ x : Fin 1 →o CorrPt) 0

lemma corr_vertex_ext {x y : corrNerve _⦋0⦌} (h : x 0 = y 0) : x = y :=
  OrderHom.ext _ _ (funext fun j => by fin_cases j; exact h)

lemma corr_hom_ext {A : SSet.{0}} {f g : A ⟶ corrNerve} (h : ∀ x, cpv f x = cpv g x) :
    f = g := by
  ext ⟨n⟩ s j
  all_goals
    induction n using SimplexCategory.rec with | _ d => ?_
    have hf : (f.app _ s : Fin (d + 1) →o CorrPt) j =
        cpv f (A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s) := by
      unfold cpv; rw [NatTrans.naturality_apply]; rfl
    have hg : (g.app _ s : Fin (d + 1) →o CorrPt) j =
        cpv g (A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s) := by
      unfold cpv; rw [NatTrans.naturality_apply]; rfl
    have key := hf.trans ((h _).trans hg.symm)
    first
      | exact congrArg (fun p : CorrPt => (p.1.1 : ℕ)) key
      | exact congrArg (fun p : CorrPt => (p.1.2 : ℕ)) key

lemma corr_edge (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ corrNerve) (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) :
    cpv σ (hv i a) = σ.app _ (horn.edge _ i a b hab H) 0 ∧
      cpv σ (hv i b) = σ.app _ (horn.edge _ i a b hab H) 1 := by
  have ha : hv i a = (Λ[n + 2, i] : SSet.{0}).δ 1 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  have hb : hv i b = (Λ[n + 2, i] : SSet.{0}).δ 0 (horn.edge _ i a b hab H) :=
    Subtype.ext (vertex_ext rfl)
  unfold cpv
  rw [ha, hb, SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply,
    NatTrans.naturality_apply]
  exact ⟨rfl, rfl⟩

lemma corr_le (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ corrNerve) (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) : cpv σ (hv i a) ≤ cpv σ (hv i b) := by
  obtain ⟨ha, hb⟩ := corr_edge σ a b hab H
  rw [ha, hb]
  exact OrderHom.monotone (σ.app _ (horn.edge _ i a b hab H)) (show (0 : Fin 2) ≤ 1 by decide)

noncomputable def corrOfMono {k : ℕ} (v : Fin (k + 1) →o CorrPt) :
    (Δ[k] : SSet.{0}) ⟶ corrNerve where
  app _ := TypeCat.ofHom fun y => v.comp (stdSimplex.asOrderHom y)

lemma corr_hasLift {σ : (Λ[n + 2, i] : SSet.{0}) ⟶ corrNerve} {τ : Δ[n + 2] ⟶ Δ[1]}
    (sq : CommSq σ Λ[n + 2, i].ι corrProj τ) (hmono : Monotone fun j => cpv σ (hv i j)) :
    sq.HasLift := by
  let l := corrOfMono ⟨fun j => cpv σ (hv i j), hmono⟩
  have hl : Λ[n + 2, i].ι ≫ l = σ := corr_hom_ext fun x => by
    rw [horn_vertex_eq x]; rfl
  refine ⟨⟨{ l := l, fac_left := hl, fac_right := hom_ext_vert fun y => ?_ }⟩⟩
  have hy : y = Λ[n + 2, i].ι.app _ (hv i (y 0)) := vertex_ext rfl
  rw [hy]
  change vert (Λ[n + 2, i].ι ≫ l ≫ corrProj) _ = vert (Λ[n + 2, i].ι ≫ τ) _
  rw [← sq.w, ← Category.assoc, hl]

lemma corr_monotone_of_three {k : ℕ} {i : Fin (k + 4)}
    (σ : (Λ[k + 3, i] : SSet.{0}) ⟶ corrNerve) : Monotone fun j => cpv σ (hv i j) := by
  rw [Fin.monotone_iff_le_succ]
  intro j
  exact corr_le σ _ _ (Fin.castSucc_le_succ j) (Finset.card_le_three.trans (by omega))

theorem innerFibration_corrProj : InnerFibration corrProj := by
  refine ⟨fun _ _ _ hf => ?_⟩
  obtain @⟨n, i, h0, hn⟩ := hf
  refine ⟨fun {σ τ} sq => corr_hasLift sq ?_⟩
  cases n with
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases i
    · exact absurd h0 (by decide)
    · fin_cases j
      · exact corr_le σ 0 1 (by decide) (by decide)
      · exact corr_le σ 1 2 (by decide) (by decide)
    · exact absurd hn (by decide)
  | succ k => exact corr_monotone_of_three σ

lemma corr_vert_sq {N : ℕ} {i' : Fin (N + 3)} {σ : (Λ[N + 2, i'] : SSet.{0}) ⟶ corrNerve}
    {τ : Δ[N + 2] ⟶ Δ[1]} (sq : CommSq σ Λ[N + 2, i'].ι corrProj τ) (j : Fin (N + 3)) :
    (cpv σ (hv i' j)).1.1 = yonedaEquiv τ j := by
  have h : stdSimplex.const (N + 2) j (op ⦋0⦌) = Λ[N + 2, i'].ι.app _ (hv i' j) :=
    vertex_ext rfl
  rw [← vert_std τ j, h]
  change vert (σ ≫ corrProj) (hv i' j) = vert (Λ[N + 2, i'].ι ≫ τ) (hv i' j)
  rw [sq.w]

lemma corr_cart (e : corrNerve _⦋1⦌)
    (he : ∀ a : CorrPt, a ≤ e 1 → a.1.1 ≤ (e 0).1.1 → a ≤ e 0) :
    e ∈ cartesianEdges corrProj := by
  intro n σ τ hσ sq
  apply corr_hasLift sq
  cases n with
  | succ k => exact corr_monotone_of_three σ
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · obtain ⟨h1, h2⟩ := corr_edge σ 1 2 (by decide) (by decide)
      have h02 := corr_le σ 0 2 (by decide) (by decide)
      have t : yonedaEquiv τ 0 ≤ yonedaEquiv τ 1 :=
        stdSimplex.monotone_apply (yonedaEquiv τ) (show (0 : Fin 3) ≤ 1 by decide)
      rw [← corr_vert_sq sq, ← corr_vert_sq sq] at t
      have hσ' : σ.app _ (horn.edge _ (Fin.last _) 1 2 (by decide) (by decide)) = e := hσ
      rw [hσ'] at h1 h2
      change cpv σ (hv _ 0) ≤ cpv σ (hv _ 1)
      exact (he _ (h02.trans_eq h2) (t.trans_eq (congrArg (fun p => p.1.1) h1))).trans_eq
        h1.symm
    · exact corr_le σ 1 2 (by decide) (by decide)

lemma corr_cocart (e : corrNerve _⦋1⦌)
    (he : ∀ b : CorrPt, e 0 ≤ b → (e 1).1.1 ≤ b.1.1 → e 1 ≤ b) :
    e ∈ cocartesianEdges corrProj := by
  intro n σ τ hσ sq
  apply corr_hasLift sq
  cases n with
  | succ k => exact corr_monotone_of_three σ
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · exact corr_le σ 0 1 (by decide) (by decide)
    · obtain ⟨h0, h1⟩ := corr_edge σ 0 1 (by decide) (by decide)
      have h02 := corr_le σ 0 2 (by decide) (by decide)
      have t : yonedaEquiv τ 1 ≤ yonedaEquiv τ 2 :=
        stdSimplex.monotone_apply (yonedaEquiv τ) (show (1 : Fin 3) ≤ 2 by decide)
      rw [← corr_vert_sq sq, ← corr_vert_sq sq] at t
      have hσ' : σ.app _ (horn.edge _ 0 0 1 (by decide) (by decide)) = e := hσ
      rw [hσ'] at h0 h1
      change cpv σ (hv _ 1) ≤ cpv σ (hv _ 2)
      exact h1.trans_le (he _ (h0.symm.trans_le h02)
        ((congrArg (fun p => p.1.1) h1).symm.trans_le t))

def corrEdge (a b : CorrPt) (h : a ≤ b) : corrNerve _⦋1⦌ :=
  (⟨![a, b], Fin.monotone_iff_le_succ.2 fun k => by fin_cases k; exact h⟩ : Fin 2 →o CorrPt)

def fC (x : CorrPt) : CorrPt := ⟨(1, x.1.2), by simp [Prod.ext_iff]⟩

def gC (y : CorrPt) : CorrPt := ⟨(0, if y.1.2 = 0 then 0 else 1), by split <;> decide⟩

lemma fC_le : ∀ x : CorrPt, x.1.1 = 0 → x ≤ fC x := by decide

lemma fC_min : ∀ x b : CorrPt, x ≤ b → 1 ≤ b.1.1 → fC x ≤ b := by decide

lemma gC_le : ∀ y : CorrPt, y.1.1 = 1 → gC y ≤ y := by decide

lemma gC_max : ∀ y a : CorrPt, y.1.1 = 1 → a ≤ y → a.1.1 ≤ 0 → a ≤ gC y := by decide

lemma fC_gC_adj (a b : CorrPt) (ha : a.1.1 = 0) (hb : b.1.1 = 1) :
    (fC a ≤ b ↔ a ≤ b) ∧ (a ≤ gC b ↔ a ≤ b) :=
  ⟨⟨(fC_le a ha).trans, fun h => fC_min a b h hb.ge⟩,
    ⟨fun h => h.trans (gC_le b hb), fun h => gC_max b a hb h ha.le⟩⟩

theorem adjointCorrespondence : IsBicartesianFibration corrProj :=
  { innerFibration := innerFibration_corrProj
    exists_cartesian f y hy := by
      have hy' : (y 0).1.1 = f 1 := congrArg (fun v => v 0) hy
      by_cases hf : f 0 = f 1
      · refine ⟨corrEdge (y 0) (y 0) le_rfl, corr_cart _ fun a h _ => h, corr_vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact hy'.trans hf.symm
        · exact hy'
      · obtain ⟨h0, h1⟩ := edge_cases f hf
        have hy1 : (y 0).1.1 = 1 := hy'.trans h1
        refine ⟨corrEdge (gC (y 0)) (y 0) (gC_le _ hy1),
          corr_cart _ fun a ha ha' => gC_max _ a hy1 ha ha', corr_vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact h0.symm
        · exact hy'
    exists_cocartesian f x hx := by
      have hx' : (x 0).1.1 = f 0 := congrArg (fun v => v 0) hx
      by_cases hf : f 0 = f 1
      · refine ⟨corrEdge (x 0) (x 0) le_rfl, corr_cocart _ fun b h _ => h, corr_vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact hx'
        · exact hx'.trans hf
      · obtain ⟨h0, h1⟩ := edge_cases f hf
        have hx0 : (x 0).1.1 = 0 := hx'.trans h0
        refine ⟨corrEdge (x 0) (fC (x 0)) (fC_le _ hx0),
          corr_cocart _ fun b hb hb' => fC_min _ b hb hb', corr_vertex_ext rfl,
          stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact hx'
        · exact h1.symm }

lemma corr_degenerate_edge_eq (x : corrNerve _⦋1⦌) (hx : x ∈ corrNerve.degenerate 1) :
    x 0 = x 1 := by
  have hx' : x ∈ ⋃ i : Fin 1, Set.range (corrNerve.σ i) := by
    rwa [← degenerate_eq_iUnion_range_σ]
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx'
  fin_cases i
  rfl

noncomputable def corrBifibered : DoublyMarkedOver (Δ[1] : SSet.{0}) where
  obj := corrNerve
  hom := corrProj
  marked i := if i = 0 then cartesianEdges corrProj else cocartesianEdges corrProj
  degenerate_subset i x hx := by
    have h := corr_degenerate_edge_eq x hx
    split
    · exact corr_cart x fun a ha _ => ha.trans_eq h.symm
    · exact corr_cocart x fun b hb _ => h.symm.trans_le hb

theorem adjointCorrespondence_fibrant :
    corrBifibered.IsBifibered ∧ IsCartesianFibrant (forgetCartesian.obj corrBifibered) ∧
      IsCocartesianFibrant (forgetCocartesian.obj corrBifibered) :=
  ⟨⟨adjointCorrespondence, rfl, rfl⟩,
    (isBifibered_iff_fibrant _).1 ⟨adjointCorrespondence, rfl, rfl⟩⟩

lemma corrProj_edge {e : corrNerve _⦋1⦌} (h : corrProj.app _ e = ι₀₁) :
    (e 0).1.1 = 0 ∧ (e 1).1.1 = 1 :=
  ⟨congrArg (fun v => v 0) h, congrArg (fun v => v 1) h⟩

lemma cocart_target (e : corrNerve _⦋1⦌) (he : e ∈ cocartesianEdges corrProj)
    (hpe : corrProj.app _ e = ι₀₁) : e 1 = fC (e 0) := by
  obtain ⟨h0, h1⟩ := corrProj_edge hpe
  obtain ⟨g, hg1, hg0⟩ := cocartesian_factor (f := corrEdge (e 0) (fC (e 0)) (fC_le _ h0)) he
    (corr_vertex_ext rfl) h0 h1 rfl
  have a : g 0 = e 1 := congrArg (fun v => v 0) hg1
  have b : g 1 = fC (e 0) := congrArg (fun v => v 0) hg0
  exact le_antisymm
    (a.symm.trans_le ((OrderHom.monotone g (show (0 : Fin 2) ≤ 1 by decide)).trans_eq b))
    (fC_min _ _ (OrderHom.monotone e (show (0 : Fin 2) ≤ 1 by decide)) h1.ge)

lemma cart_source (e : corrNerve _⦋1⦌) (he : e ∈ cartesianEdges corrProj)
    (hpe : corrProj.app _ e = ι₀₁) : e 0 = gC (e 1) := by
  obtain ⟨h0, h1⟩ := corrProj_edge hpe
  obtain ⟨g, hg1, hg0⟩ := cartesian_factor (f := corrEdge (gC (e 1)) (e 1) (gC_le _ h1)) he
    (corr_vertex_ext rfl) rfl h0 h1
  have a : g 0 = gC (e 1) := congrArg (fun v => v 0) hg1
  have b : g 1 = e 0 := congrArg (fun v => v 0) hg0
  exact le_antisymm
    (gC_max _ _ h1 (OrderHom.monotone e (show (0 : Fin 2) ≤ 1 by decide)) h0.le)
    (a.symm.trans_le ((OrderHom.monotone g (show (0 : Fin 2) ≤ 1 by decide)).trans_eq b))

theorem adjointCorrespondence_adjunction :
    (∀ e ∈ cocartesianEdges corrProj, corrProj.app _ e = ι₀₁ → e 1 = fC (e 0)) ∧
    (∀ e ∈ cartesianEdges corrProj, corrProj.app _ e = ι₀₁ → e 0 = gC (e 1)) ∧
    (∀ a b : CorrPt, a.1.1 = 0 → b.1.1 = 1 → (fC a ≤ b ↔ a ≤ b) ∧ (a ≤ gC b ↔ a ≤ b)) ∧
    ∀ x y : corrNerve _⦋0⦌, corrProj.app _ x = (Δ[1] : SSet.{0}).δ 1 ι₀₁ →
      corrProj.app _ y = (Δ[1] : SSet.{0}).δ 0 ι₀₁ →
      ∃ e ∈ cocartesianEdges corrProj, ∃ e' ∈ cartesianEdges corrProj,
        corrNerve.δ 1 e = x ∧ corrProj.app _ e = ι₀₁ ∧ corrNerve.δ 0 e' = y ∧
        corrProj.app _ e' = ι₀₁ ∧
        ((∃ f : corrNerve _⦋1⦌, corrNerve.δ 1 f = x ∧ corrNerve.δ 0 f = y) ↔
          ∃ g : corrNerve _⦋1⦌, corrNerve.δ 1 g = corrNerve.δ 0 e ∧ corrNerve.δ 0 g = y) ∧
        ((∃ f : corrNerve _⦋1⦌, corrNerve.δ 1 f = x ∧ corrNerve.δ 0 f = y) ↔
          ∃ g : corrNerve _⦋1⦌, corrNerve.δ 1 g = x ∧ corrNerve.δ 0 g = corrNerve.δ 1 e') :=
  ⟨cocart_target, cart_source, fC_gC_adj,
    fun x y hx hy => adjunction_of_bicartesian adjointCorrespondence x y hx hy⟩

lemma pr₂_const_of_cart (e : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌) (he : e ∈ cartesianEdges pr₂)
    (hpe : pr₂.app _ e = ι₀₁) : e.1 0 = e.1 1 := by
  by_contra hne
  obtain ⟨a0, a1⟩ := edge_cases e.1 hne
  have h2 : e.2 = ι₀₁ := hpe
  let f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (stdSimplex.edge 1 1 1 le_rfl, ι₀₁)
  have hf : (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 f = (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 e :=
    Prod.ext (vertex_ext a1.symm) (vertex_ext (congrArg (fun v => v 1) h2).symm)
  obtain ⟨g, hg1, hg0⟩ := cartesian_factor he hf rfl
    (congrArg (fun v => v 0) h2) (congrArg (fun v => v 1) h2)
  have b1 : g.1 0 = 1 := congrArg (fun v => v.1 0) hg1
  have b0 : g.1 1 = 0 := (congrArg (fun v => v.1 0) hg0).trans a0
  have : g.1 0 ≤ g.1 1 := stdSimplex.monotone_apply g.1 (show (0 : Fin 2) ≤ 1 by decide)
  rw [b1, b0] at this
  exact absurd this (by decide)

lemma pr₂_const_of_cocart (e : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌) (he : e ∈ cocartesianEdges pr₂)
    (hpe : pr₂.app _ e = ι₀₁) : e.1 0 = e.1 1 := by
  by_contra hne
  obtain ⟨a0, a1⟩ := edge_cases e.1 hne
  have h2 : e.2 = ι₀₁ := hpe
  let f : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (stdSimplex.edge 1 0 0 le_rfl, ι₀₁)
  have hf : (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 f = (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 e :=
    Prod.ext (vertex_ext a0.symm) (vertex_ext (congrArg (fun v => v 0) h2).symm)
  obtain ⟨g, hg1, hg0⟩ := cocartesian_factor he hf
    (congrArg (fun v => v 0) h2) (congrArg (fun v => v 1) h2) (rfl : vert pr₂ _ = 1)
  have b1 : g.1 0 = 1 := (congrArg (fun v => v.1 0) hg1).trans a1
  have b0 : g.1 1 = 0 := congrArg (fun v => v.1 0) hg0
  have : g.1 0 ≤ g.1 1 := stdSimplex.monotone_apply g.1 (show (0 : Fin 2) ≤ 1 by decide)
  rw [b1, b0] at this
  exact absurd this (by decide)

def c₀₁ : CorrPt := ⟨(0, 1), by decide⟩

def d₁₂ : CorrPt := ⟨(1, 2), by decide⟩

def corrE : corrNerve _⦋1⦌ := corrEdge c₀₁ d₁₂ (by decide)

theorem adjointCorrespondence_separation :
    (∀ e : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌, pr₂.app _ e = ι₀₁ →
      (e ∈ cartesianEdges pr₂ ↔ e ∈ cocartesianEdges pr₂)) ∧
    (corrProj.app _ corrE = ι₀₁ ∧ corrE ∈ cartesianEdges corrProj ∧
      corrE ∉ cocartesianEdges corrProj) ∧
    fC ⟨(0, 0), by decide⟩ ≠ fC c₀₁ ∧ gC ⟨(1, 0), by decide⟩ ≠ gC d₁₂ ∧
    ¬ IsBicartesianFibration vertex₀ := by
  have hpe : corrProj.app _ corrE = ι₀₁ := stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl
  refine ⟨fun e hpe' => ⟨fun h => pr₂_cocart e (pr₂_const_of_cart e h hpe'),
      fun h => pr₂_cart e (pr₂_const_of_cocart e h hpe')⟩,
    ⟨hpe, corr_cart _ (by decide), fun h => ?_⟩, by decide, by decide,
    not_isBicartesianFibration_vertex₀⟩
  have := cocart_target _ h hpe
  exact absurd this (by decide)

end SSet.BicartesianSanity

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open SSet.BicartesianSanity

namespace SSet.BicartesianInhabitants

variable {m k : ℕ}

lemma vert_stdMap (g : ⦋m⦌ ⟶ ⦋k⦌) (x : (Δ[m] : SSet.{0}) _⦋0⦌) :
    vert (stdSimplex.map g) x = g.toOrderHom (x 0) := rfl

lemma degenerate_edge_eq' (x : (Δ[m] : SSet.{0}) _⦋1⦌)
    (hx : x ∈ (Δ[m] : SSet.{0}).degenerate 1) : x 0 = x 1 := by
  have hx' : x ∈ ⋃ i : Fin 1, Set.range ((Δ[m] : SSet.{0}).σ i) := by
    rwa [← degenerate_eq_iUnion_range_σ]
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx'
  fin_cases i
  rfl

lemma degenerate_triangle_eq (t : (Δ[m] : SSet.{0}) _⦋2⦌)
    (ht : t ∈ (Δ[m] : SSet.{0}).degenerate 2) : t 0 = t 1 ∨ t 1 = t 2 := by
  have ht' : t ∈ ⋃ i : Fin 2, Set.range ((Δ[m] : SSet.{0}).σ i) := by
    rwa [← degenerate_eq_iUnion_range_σ]
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 ht'
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

abbrev cv : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 1

noncomputable abbrev corr : (Δ[3] : SSet.{0}) ⟶ Δ[1] := stdSimplex.map cv

noncomputable abbrev constCorr (a : Fin 2) : (Δ[3] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.const ⦋3⦌ ⦋1⦌ a)

lemma over_corr (a : ⦋3⦌ ⟶ ⦋3⦌)
    (h : ∀ v : Fin 4, cv.toOrderHom (a.toOrderHom v) = cv.toOrderHom v) :
    stdSimplex.map a ≫ corr = corr :=
  hom_ext_vert fun x => h (x 0)

lemma corr_edge (e : (Δ[3] : SSet.{0}) _⦋1⦌) (hq : corr.app _ e = ι₀₁) :
    cv.toOrderHom (e 0) = 0 ∧ cv.toOrderHom (e 1) = 1 :=
  ⟨congrArg (fun v => v 0) hq, congrArg (fun v => v 1) hq⟩

lemma cart_of_crit (g : ⦋m⦌ ⟶ ⦋k⦌) (e : (Δ[m] : SSet.{0}) _⦋1⦌)
    (he : ∀ z, z ≤ e 1 → g.toOrderHom z ≤ g.toOrderHom (e 0) → z ≤ e 0) :
    e ∈ cartesianEdges (stdSimplex.map g) := by
  intro n σ τ hσ sq
  apply hasLift_of_monotone sq
  cases n with
  | succ l => exact monotone_of_three σ
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · obtain ⟨h1, h2⟩ := vert_edge σ 1 2 (by decide) (by decide)
      have h02 := vert_le σ 0 2 (by decide) (by decide)
      have t : yonedaEquiv τ 0 ≤ yonedaEquiv τ 1 :=
        stdSimplex.monotone_apply (yonedaEquiv τ) (show (0 : Fin 3) ≤ 1 by decide)
      rw [← vert_sq sq, ← vert_sq sq, vert_stdMap, vert_stdMap] at t
      have hσ' : σ.app _ (horn.edge _ (Fin.last _) 1 2 (by decide) (by decide)) = e := hσ
      rw [hσ'] at h1 h2
      change vert σ (hv _ 0) ≤ vert σ (hv _ 1)
      change g.toOrderHom (vert σ (hv _ 0)) ≤ g.toOrderHom (vert σ (hv _ 1)) at t
      rw [h1] at t ⊢
      exact he _ (h02.trans_eq h2) t
    · exact vert_le σ 1 2 (by decide) (by decide)

lemma cocart_of_crit (g : ⦋m⦌ ⟶ ⦋k⦌) (e : (Δ[m] : SSet.{0}) _⦋1⦌)
    (he : ∀ z, e 0 ≤ z → g.toOrderHom (e 1) ≤ g.toOrderHom z → e 1 ≤ z) :
    e ∈ cocartesianEdges (stdSimplex.map g) := by
  intro n σ τ hσ sq
  apply hasLift_of_monotone sq
  cases n with
  | succ l => exact monotone_of_three σ
  | zero =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    fin_cases j
    · exact vert_le σ 0 1 (by decide) (by decide)
    · obtain ⟨h0, h1⟩ := vert_edge σ 0 1 (by decide) (by decide)
      have h02 := vert_le σ 0 2 (by decide) (by decide)
      have t : yonedaEquiv τ 1 ≤ yonedaEquiv τ 2 :=
        stdSimplex.monotone_apply (yonedaEquiv τ) (show (1 : Fin 3) ≤ 2 by decide)
      rw [← vert_sq sq, ← vert_sq sq, vert_stdMap, vert_stdMap] at t
      have hσ' : σ.app _ (horn.edge _ 0 0 1 (by decide) (by decide)) = e := hσ
      rw [hσ'] at h0 h1
      change vert σ (hv _ 1) ≤ vert σ (hv _ 2)
      change g.toOrderHom (vert σ (hv _ 1)) ≤ g.toOrderHom (vert σ (hv _ 2)) at t
      rw [h1] at t ⊢
      exact he _ (h0.symm.trans_le h02) t

lemma not_cart_of (g : ⦋m⦌ ⟶ ⦋k⦌) (e : (Δ[m] : SSet.{0}) _⦋1⦌) (z : Fin (m + 1))
    (hz : z ≤ e 1) (hg : g.toOrderHom z ≤ g.toOrderHom (e 0)) (hze : ¬ z ≤ e 0) :
    e ∉ cartesianEdges (stdSimplex.map g) := by
  intro h
  have he : e 0 ≤ e 1 := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  let f₀₂ : (Δ[1] : SSet.{0}) ⟶ Δ[m] := yonedaEquiv.symm (stdSimplex.edge m z (e 1) hz)
  let f₁₂ : (Δ[1] : SSet.{0}) ⟶ Δ[m] := yonedaEquiv.symm e
  have w : stdSimplex.δ (0 : Fin 2) ≫ f₀₂ = stdSimplex.δ (0 : Fin 2) ≫ f₁₂ :=
    hom_ext_vert fun x => by rw [vertex_Δ₀ x]; rfl
  let σ := horn₂₂.isPushout.desc _ _ w
  have hσ : σ.app _ (horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2)
      (Fin.le_last _) (by decide)) = e := by
    have : horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2) (Fin.le_last _)
        (by decide) = horn₂₂.ι₁₂.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₂.ι₁₂ ≫ σ).app _ ι₀₁ = e
    rw [IsPushout.inr_desc]
    exact yonedaEquiv.apply_symm_apply e
  let τ : (Δ[2] : SSet.{0}) ⟶ Δ[k] :=
    yonedaEquiv.symm (stdSimplex.triangle (g.toOrderHom z) (g.toOrderHom (e 0))
      (g.toOrderHom (e 1)) hg (g.toOrderHom.monotone he))
  have h0 : hv (n := 0) 2 0 = horn₂₂.ι₀₂.app _ (stdSimplex.const 1 0 _) :=
    Subtype.ext (vertex_ext rfl)
  have h1 : hv (n := 0) 2 1 = horn₂₂.ι₁₂.app _ (stdSimplex.const 1 0 _) :=
    Subtype.ext (vertex_ext rfl)
  have h2 : hv (n := 0) 2 2 = horn₂₂.ι₁₂.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  have sq : CommSq σ Λ[2, 2].ι (stdSimplex.map g) τ := ⟨hom_ext_vert fun x => by
    rw [horn_vertex_eq x]
    generalize x.1 0 = j
    change vert (stdSimplex.map g) (σ.app _ _) = vert τ (stdSimplex.const 2 j _)
    rw [vert_stdMap, vert_std]
    fin_cases j
    · change g.toOrderHom (vert σ (hv (n := 0) 2 0)) = yonedaEquiv τ 0
      rw [h0, vert_comp, IsPushout.inl_desc]; rfl
    · change g.toOrderHom (vert σ (hv (n := 0) 2 1)) = yonedaEquiv τ 1
      rw [h1, vert_comp, IsPushout.inr_desc]; rfl
    · change g.toOrderHom (vert σ (hv (n := 0) 2 2)) = yonedaEquiv τ 2
      rw [h2, vert_comp, IsPushout.inr_desc]; rfl⟩
  refine not_hasLift sq 0 1 (by decide) ?_ (h 0 σ τ hσ sq)
  rw [h0, h1, vert_comp, vert_comp, IsPushout.inl_desc, IsPushout.inr_desc]
  exact not_le.1 hze

lemma not_cocart_of (g : ⦋m⦌ ⟶ ⦋k⦌) (e : (Δ[m] : SSet.{0}) _⦋1⦌) (z : Fin (m + 1))
    (hz : e 0 ≤ z) (hg : g.toOrderHom (e 1) ≤ g.toOrderHom z) (hze : ¬ e 1 ≤ z) :
    e ∉ cocartesianEdges (stdSimplex.map g) := by
  intro h
  have he : e 0 ≤ e 1 := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  let f₀₁ : (Δ[1] : SSet.{0}) ⟶ Δ[m] := yonedaEquiv.symm e
  let f₀₂ : (Δ[1] : SSet.{0}) ⟶ Δ[m] := yonedaEquiv.symm (stdSimplex.edge m (e 0) z hz)
  have w : stdSimplex.δ (1 : Fin 2) ≫ f₀₁ = stdSimplex.δ (1 : Fin 2) ≫ f₀₂ :=
    hom_ext_vert fun x => by rw [vertex_Δ₀ x]; rfl
  let σ := horn₂₀.isPushout.desc _ _ w
  have hσ : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = e := by
    have : horn.edge 2 0 0 1 (Fin.zero_le _) (by decide) = horn₂₀.ι₀₁.app _ ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    rw [this]
    change (horn₂₀.ι₀₁ ≫ σ).app _ ι₀₁ = e
    rw [IsPushout.inl_desc]
    exact yonedaEquiv.apply_symm_apply e
  let τ : (Δ[2] : SSet.{0}) ⟶ Δ[k] :=
    yonedaEquiv.symm (stdSimplex.triangle (g.toOrderHom (e 0)) (g.toOrderHom (e 1))
      (g.toOrderHom z) (g.toOrderHom.monotone he) hg)
  have h0 : hv (n := 0) 0 0 = horn₂₀.ι₀₁.app _ (stdSimplex.const 1 0 _) :=
    Subtype.ext (vertex_ext rfl)
  have h1 : hv (n := 0) 0 1 = horn₂₀.ι₀₁.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  have h2 : hv (n := 0) 0 2 = horn₂₀.ι₀₂.app _ (stdSimplex.const 1 1 _) :=
    Subtype.ext (vertex_ext rfl)
  have sq : CommSq σ Λ[2, 0].ι (stdSimplex.map g) τ := ⟨hom_ext_vert fun x => by
    rw [horn_vertex_eq x]
    generalize x.1 0 = j
    change vert (stdSimplex.map g) (σ.app _ _) = vert τ (stdSimplex.const 2 j _)
    rw [vert_stdMap, vert_std]
    fin_cases j
    · change g.toOrderHom (vert σ (hv (n := 0) 0 0)) = yonedaEquiv τ 0
      rw [h0, vert_comp, IsPushout.inl_desc]; rfl
    · change g.toOrderHom (vert σ (hv (n := 0) 0 1)) = yonedaEquiv τ 1
      rw [h1, vert_comp, IsPushout.inl_desc]; rfl
    · change g.toOrderHom (vert σ (hv (n := 0) 0 2)) = yonedaEquiv τ 2
      rw [h2, vert_comp, IsPushout.inr_desc]; rfl⟩
  refine not_hasLift sq 1 2 (by decide) ?_ (h 0 σ τ hσ sq)
  rw [h1, h2, vert_comp, vert_comp, IsPushout.inl_desc, IsPushout.inr_desc]
  exact not_le.1 hze

theorem cart_iff (g : ⦋m⦌ ⟶ ⦋k⦌) (e : (Δ[m] : SSet.{0}) _⦋1⦌) :
    e ∈ cartesianEdges (stdSimplex.map g) ↔
      ∀ z, z ≤ e 1 → g.toOrderHom z ≤ g.toOrderHom (e 0) → z ≤ e 0 :=
  ⟨fun h z hz hg => by_contra fun hze => not_cart_of g e z hz hg hze h, cart_of_crit g e⟩

theorem cocart_iff (g : ⦋m⦌ ⟶ ⦋k⦌) (e : (Δ[m] : SSet.{0}) _⦋1⦌) :
    e ∈ cocartesianEdges (stdSimplex.map g) ↔
      ∀ z, e 0 ≤ z → g.toOrderHom (e 1) ≤ g.toOrderHom z → e 1 ≤ z :=
  ⟨fun h z hz hg => by_contra fun hze => not_cocart_of g e z hz hg hze h, cocart_of_crit g e⟩

end SSet.BicartesianInhabitants

open SSet.BicartesianInhabitants

namespace SSet.IsBicartesianFibration

theorem adjunctionCorrespondence : IsBicartesianFibration corr :=
  { innerFibration := innerFibration_std _
    exists_cartesian := fun f y hy => by
      have hy' : cv.toOrderHom (y 0) = f 1 := congrArg (fun v => v 0) hy
      by_cases hf : f 0 = f 1
      · refine ⟨stdSimplex.edge 3 (y 0) (y 0) le_rfl, cart_of_crit _ _ fun z hz _ => hz,
          vertex_ext rfl, stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact hy'.trans hf.symm
        · exact hy'
      · obtain ⟨h0, h1⟩ := edge_cases f hf
        have k1 : ∀ v : Fin 4, cv.toOrderHom v = 1 → 1 ≤ v := by decide
        have k2 : ∀ z : Fin 4, cv.toOrderHom z ≤ cv.toOrderHom 1 → z ≤ 1 := by decide
        refine ⟨stdSimplex.edge 3 1 (y 0) (k1 _ (hy'.trans h1)),
          cart_of_crit _ _ fun z _ hz => k2 z hz, vertex_ext rfl, stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact (show cv.toOrderHom 1 = 0 by decide).trans h0.symm
        · exact hy'
    exists_cocartesian := fun f x hx => by
      have hx' : cv.toOrderHom (x 0) = f 0 := congrArg (fun v => v 0) hx
      by_cases hf : f 0 = f 1
      · refine ⟨stdSimplex.edge 3 (x 0) (x 0) le_rfl, cocart_of_crit _ _ fun z hz _ => hz,
          vertex_ext rfl, stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact hx'
        · exact hx'.trans hf
      · obtain ⟨h0, h1⟩ := edge_cases f hf
        have k3 : ∀ v : Fin 4, cv.toOrderHom v = 0 → v ≤ 2 := by decide
        have k4 : ∀ z : Fin 4, cv.toOrderHom 2 ≤ cv.toOrderHom z → 2 ≤ z := by decide
        refine ⟨stdSimplex.edge 3 (x 0) 2 (k3 _ (hx'.trans h0)),
          cocart_of_crit _ _ fun z _ hz => k4 z hz, vertex_ext rfl, stdSimplex.ext _ _ fun j => ?_⟩
        fin_cases j
        · exact hx'
        · exact (show cv.toOrderHom 2 = 1 by decide).trans h1.symm }

theorem adjunctionCorrespondence_cartesian_source (e : (Δ[3] : SSet.{0}) _⦋1⦌)
    (he : e ∈ cartesianEdges corr) (hq : corr.app _ e = ι₀₁) : e 0 = 1 := by
  obtain ⟨c0, c1⟩ := corr_edge e hq
  by_contra hne
  have k : ∀ a b : Fin 4, cv.toOrderHom a = 0 → cv.toOrderHom b = 1 → a ≠ 1 →
      1 ≤ b ∧ cv.toOrderHom 1 ≤ cv.toOrderHom a ∧ ¬ 1 ≤ a := by decide
  obtain ⟨k1, k2, k3⟩ := k _ _ c0 c1 hne
  exact not_cart_of cv e 1 k1 k2 k3 he

theorem adjunctionCorrespondence_cocartesian_target (e : (Δ[3] : SSet.{0}) _⦋1⦌)
    (he : e ∈ cocartesianEdges corr) (hq : corr.app _ e = ι₀₁) : e 1 = 2 := by
  obtain ⟨c0, c1⟩ := corr_edge e hq
  by_contra hne
  have k : ∀ a b : Fin 4, cv.toOrderHom a = 0 → cv.toOrderHom b = 1 → b ≠ 2 →
      a ≤ 2 ∧ cv.toOrderHom b ≤ cv.toOrderHom 2 ∧ ¬ b ≤ 2 := by decide
  obtain ⟨k1, k2, k3⟩ := k _ _ c0 c1 hne
  exact not_cocart_of cv e 2 k1 k2 k3 he

theorem constCorr_one_exists_cartesian_fails :
    InnerFibration (constCorr 1) ∧
    (∀ (f : (Δ[1] : SSet.{0}) _⦋1⦌) (x : (Δ[3] : SSet.{0}) _⦋0⦌)
      (_ : (constCorr 1).app _ x = (Δ[1] : SSet.{0}).δ 1 f),
      ∃ e ∈ cocartesianEdges (constCorr 1), (Δ[3] : SSet.{0}).δ 1 e = x ∧
        (constCorr 1).app _ e = f) ∧
    ¬ ∀ (f : (Δ[1] : SSet.{0}) _⦋1⦌) (y : (Δ[3] : SSet.{0}) _⦋0⦌)
      (_ : (constCorr 1).app _ y = (Δ[1] : SSet.{0}).δ 0 f),
      ∃ e ∈ cartesianEdges (constCorr 1), (Δ[3] : SSet.{0}).δ 0 e = y ∧
        (constCorr 1).app _ e = f := by
  refine ⟨innerFibration_std _, fun f x hx => ?_, fun h => ?_⟩
  · have hx' : (1 : Fin 2) = f 0 := congrArg (fun v => v 0) hx
    have hf : f 0 ≤ f 1 := stdSimplex.monotone_apply f (show (0 : Fin 2) ≤ 1 by decide)
    have hf1 : (1 : Fin 2) = f 1 := le_antisymm (hx'.trans_le hf) (Fin.le_last _)
    refine ⟨stdSimplex.edge 3 (x 0) (x 0) le_rfl, cocart_of_crit _ _ fun z hz _ => hz,
      vertex_ext rfl, stdSimplex.ext _ _ fun j => ?_⟩
    fin_cases j
    · exact hx'
    · exact hf1
  · obtain ⟨e, -, -, he⟩ := h ι₀₁ (stdSimplex.const 3 0 _) (vertex_ext rfl)
    have h10 : (1 : Fin 2) = 0 := congrArg (fun v => v 0) he
    exact absurd h10 (by decide)

theorem constCorr_zero_exists_cocartesian_fails :
    InnerFibration (constCorr 0) ∧
    (∀ (f : (Δ[1] : SSet.{0}) _⦋1⦌) (y : (Δ[3] : SSet.{0}) _⦋0⦌)
      (_ : (constCorr 0).app _ y = (Δ[1] : SSet.{0}).δ 0 f),
      ∃ e ∈ cartesianEdges (constCorr 0), (Δ[3] : SSet.{0}).δ 0 e = y ∧
        (constCorr 0).app _ e = f) ∧
    ¬ ∀ (f : (Δ[1] : SSet.{0}) _⦋1⦌) (x : (Δ[3] : SSet.{0}) _⦋0⦌)
      (_ : (constCorr 0).app _ x = (Δ[1] : SSet.{0}).δ 1 f),
      ∃ e ∈ cocartesianEdges (constCorr 0), (Δ[3] : SSet.{0}).δ 1 e = x ∧
        (constCorr 0).app _ e = f := by
  refine ⟨innerFibration_std _, fun f y hy => ?_, fun h => ?_⟩
  · have hy' : (0 : Fin 2) = f 1 := congrArg (fun v => v 0) hy
    have hf : f 0 ≤ f 1 := stdSimplex.monotone_apply f (show (0 : Fin 2) ≤ 1 by decide)
    have hf0 : (0 : Fin 2) = f 0 := le_antisymm (Fin.zero_le _) (hf.trans_eq hy'.symm)
    refine ⟨stdSimplex.edge 3 (y 0) (y 0) le_rfl, cart_of_crit _ _ fun z hz _ => hz,
      vertex_ext rfl, stdSimplex.ext _ _ fun j => ?_⟩
    fin_cases j
    · exact hf0
    · exact hy'
  · obtain ⟨e, -, -, he⟩ := h ι₀₁ (stdSimplex.const 3 0 _) (vertex_ext rfl)
    have h01 : (0 : Fin 2) = 1 := congrArg (fun v => v 1) he
    exact absurd h01 (by decide)

end SSet.IsBicartesianFibration

namespace SSet.MarkedOver

noncomputable def bifiberedCorrespondence : DoublyMarkedOver (Δ[1] : SSet.{0}) where
  obj := Δ[3]
  hom := corr
  marked i := if i = 0 then cartesianEdges corr else cocartesianEdges corr
  degenerate_subset i x hx := by
    have h := degenerate_edge_eq' x hx
    split
    · exact cart_of_crit _ _ fun _ hz _ => hz.trans_eq h.symm
    · exact cocart_of_crit _ _ fun _ hz _ => h.symm.trans_le hz

theorem bifiberedCorrespondence_isBifibered : bifiberedCorrespondence.IsBifibered :=
  ⟨IsBicartesianFibration.adjunctionCorrespondence, rfl, rfl⟩

theorem bifiberedCorrespondence_markings :
    stdSimplex.edge 3 1 3 (by decide) ∈ bifiberedCorrespondence.marked 0 ∧
    stdSimplex.edge 3 1 3 (by decide) ∉ bifiberedCorrespondence.marked 1 ∧
    stdSimplex.edge 3 0 2 (by decide) ∈ bifiberedCorrespondence.marked 1 ∧
    stdSimplex.edge 3 0 2 (by decide) ∉ bifiberedCorrespondence.marked 0 :=
  ⟨(cart_iff cv _).2 (by decide), not_cocart_of cv _ 2 (by decide) (by decide) (by decide),
    (cocart_iff cv _).2 (by decide), not_cart_of cv _ 1 (by decide) (by decide) (by decide)⟩

noncomputable def bifiberedSwap : DoublyMarkedOver (Δ[1] : SSet.{0}) where
  obj := Δ[3]
  hom := corr
  marked i := bifiberedCorrespondence.marked (1 - i)
  degenerate_subset i := bifiberedCorrespondence.degenerate_subset (1 - i)

theorem bifiberedSwap_not_isBifibered : ¬ bifiberedSwap.IsBifibered := by
  rintro ⟨-, h, -⟩
  have h02 : stdSimplex.edge 3 0 2 (by decide) ∈ bifiberedSwap.marked 0 :=
    bifiberedCorrespondence_markings.2.2.1
  rw [h] at h02
  exact bifiberedCorrespondence_markings.2.2.2 h02

end SSet.MarkedOver

namespace SSet.BicartesianInhabitants

abbrev rv : ⦋3⦌ ⟶ ⦋3⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0

abbrev rv₀ : ⦋3⦌ ⟶ ⦋3⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1

abbrev rv₁ : ⦋3⦌ ⟶ ⦋3⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.δ 2

def edge₁₂ : (Δ[3] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 3 1 2 (by decide)

def edge₀₂ : (Δ[3] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 3 0 2 (by decide)

lemma map_cart (a : ⦋3⦌ ⟶ ⦋3⦌)
    (k : ∀ x y : Fin 4, x ≤ y → (∀ z, z ≤ y → cv.toOrderHom z ≤ cv.toOrderHom x → z ≤ x) →
      ∀ z, z ≤ a.toOrderHom y → cv.toOrderHom z ≤ cv.toOrderHom (a.toOrderHom x) →
        z ≤ a.toOrderHom x)
    (e : (Δ[3] : SSet.{0}) _⦋1⦌) (he : e ∈ cartesianEdges corr) :
    (stdSimplex.map a).app _ e ∈ cartesianEdges corr :=
  (cart_iff cv _).2 (k _ _ (stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide))
    ((cart_iff cv e).1 he))

lemma map_cocart (a : ⦋3⦌ ⟶ ⦋3⦌)
    (k : ∀ x y : Fin 4, x ≤ y → (∀ z, x ≤ z → cv.toOrderHom y ≤ cv.toOrderHom z → y ≤ z) →
      ∀ z, a.toOrderHom x ≤ z → cv.toOrderHom (a.toOrderHom y) ≤ cv.toOrderHom z →
        a.toOrderHom y ≤ z)
    (e : (Δ[3] : SSet.{0}) _⦋1⦌) (he : e ∈ cocartesianEdges corr) :
    (stdSimplex.map a).app _ e ∈ cocartesianEdges corr :=
  (cocart_iff cv _).2 (k _ _ (stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide))
    ((cocart_iff cv e).1 he))

end SSet.BicartesianInhabitants

namespace SSet.MarkedOver.Hom

noncomputable def collapse :
    MarkedOver.Hom bifiberedCorrespondence bifiberedCorrespondence where
  hom := stdSimplex.map rv
  w := over_corr rv (by decide)
  map_mem i e he := by
    fin_cases i
    · exact map_cart rv (by decide) e he
    · exact map_cocart rv (by decide) e he

theorem collapse_idempotent_ne_id :
    (collapse ≫ collapse : bifiberedCorrespondence ⟶ bifiberedCorrespondence) = collapse ∧
      collapse ≠ 𝟙 bifiberedCorrespondence := by
  refine ⟨Hom.ext (hom_ext_vert fun (x : (Δ[3] : SSet.{0}) _⦋0⦌) => ?_), fun h => ?_⟩
  · change rv.toOrderHom (rv.toOrderHom (x 0)) = rv.toOrderHom (x 0)
    generalize x 0 = a
    revert a
    decide
  · have h0 := congrArg (fun f : MarkedOver.Hom _ _ => vert f.hom (stdSimplex.const 3 0 _)) h
    change (1 : Fin 4) = 0 at h0
    exact absurd h0 (by decide)

theorem collapse_edge₀₂ :
    collapse.hom.app _ edge₀₂ = edge₁₂ ∧
      edge₀₂ ∉ bifiberedCorrespondence.marked 0 ∧ edge₀₂ ∈ bifiberedCorrespondence.marked 1 ∧
      edge₁₂ ∈ bifiberedCorrespondence.marked 0 ∧ edge₁₂ ∈ bifiberedCorrespondence.marked 1 :=
  ⟨stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl,
    not_cart_of cv _ 1 (by decide) (by decide) (by decide), (cocart_iff cv _).2 (by decide),
    (cart_iff cv _).2 (by decide), (cocart_iff cv _).2 (by decide)⟩

theorem fixes_edge₁₂ (f : bifiberedCorrespondence ⟶ bifiberedCorrespondence) :
    f.hom.app _ edge₁₂ = edge₁₂ := by
  obtain ⟨e, he⟩ : ∃ e : (Δ[3] : SSet.{0}) _⦋1⦌, f.hom.app _ edge₁₂ = e := ⟨_, rfl⟩
  have hc := (cart_iff cv e).1 (he ▸ f.map_mem 0 edge₁₂ ((cart_iff cv _).2 (by decide)))
  have hk := (cocart_iff cv e).1 (he ▸ f.map_mem 1 edge₁₂ ((cocart_iff cv _).2 (by decide)))
  have hw : corr.app _ e = corr.app _ edge₁₂ := by
    rw [← he]
    exact congrArg (fun g => g.app _ edge₁₂) f.w
  have key : ∀ x y : Fin 4, cv.toOrderHom x = cv.toOrderHom 1 →
      cv.toOrderHom y = cv.toOrderHom 2 → (1 ≤ y → cv.toOrderHom 1 ≤ cv.toOrderHom x → 1 ≤ x) →
      (x ≤ 2 → cv.toOrderHom y ≤ cv.toOrderHom 2 → y ≤ 2) → x = 1 ∧ y = 2 := by decide
  obtain ⟨k0, k1⟩ := key (e 0) (e 1) (congrArg (fun v => v 0) hw) (congrArg (fun v => v 1) hw)
    (hc 1) (hk 2)
  rw [he]
  refine stdSimplex.ext _ _ fun j => ?_
  fin_cases j
  · exact k0
  · exact k1

theorem const_w_fails :
    (∀ i e, e ∈ bifiberedCorrespondence.marked i →
      (stdSimplex.map (SimplexCategory.const ⦋3⦌ ⦋3⦌ 0)).app _ e ∈
        bifiberedCorrespondence.marked i) ∧
    ¬ stdSimplex.map (SimplexCategory.const ⦋3⦌ ⦋3⦌ 0) ≫ corr = corr := by
  refine ⟨fun i e _ => ?_, fun h => ?_⟩
  · fin_cases i
    · exact cart_of_crit _ _ fun _ hz _ => hz
    · exact cocart_of_crit _ _ fun _ hz _ => hz
  · have h3 := congrArg (fun f => vert f (stdSimplex.const 3 3 _)) h
    change (0 : Fin 2) = 1 at h3
    exact absurd h3 (by decide)

theorem rv₀_map_mem_fails :
    stdSimplex.map rv₀ ≫ corr = corr ∧
    (∀ e : (Δ[3] : SSet.{0}) _⦋1⦌, e ∈ bifiberedCorrespondence.marked 1 →
      (stdSimplex.map rv₀).app _ e ∈ bifiberedCorrespondence.marked 1) ∧
    ¬ ∀ e : (Δ[3] : SSet.{0}) _⦋1⦌, e ∈ bifiberedCorrespondence.marked 0 →
      (stdSimplex.map rv₀).app _ e ∈ bifiberedCorrespondence.marked 0 := by
  refine ⟨over_corr rv₀ (by decide), fun e he => map_cocart rv₀ (by decide) e he, fun h => ?_⟩
  · exact not_cart_of cv _ 1 (by decide) (by decide) (by decide)
      (h edge₁₂ ((cart_iff cv _).2 (by decide)))

theorem rv₁_map_mem_fails :
    stdSimplex.map rv₁ ≫ corr = corr ∧
    (∀ e : (Δ[3] : SSet.{0}) _⦋1⦌, e ∈ bifiberedCorrespondence.marked 0 →
      (stdSimplex.map rv₁).app _ e ∈ bifiberedCorrespondence.marked 0) ∧
    ¬ ∀ e : (Δ[3] : SSet.{0}) _⦋1⦌, e ∈ bifiberedCorrespondence.marked 1 →
      (stdSimplex.map rv₁).app _ e ∈ bifiberedCorrespondence.marked 1 := by
  refine ⟨over_corr rv₁ (by decide), fun e he => map_cart rv₁ (by decide) e he, fun h => ?_⟩
  · exact not_cocart_of cv _ 2 (by decide) (by decide) (by decide)
      (h edge₀₂ ((cocart_iff cv _).2 (by decide)))

end SSet.MarkedOver.Hom

namespace SSet.BicartesianInhabitants

abbrev yo (x : AugmentedSimplexCategory) : AugmentedSimplexCategoryᵒᵖ ⥤ Type := yoneda.obj x

def joinMap (x y : AugmentedSimplexCategory) :
    (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (yo x, yo y) ⟶ coneL ⋙ yo (x ⊗ y) where
  app p := TypeCat.ofHom fun fg => (fg.1 ⊗ₘ fg.2 : p.1.unop ⊗ p.2.unop ⟶ x ⊗ y)
  naturality p q u := by
    ext fg
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

noncomputable def augLeft (n : ℕ) : (Δ[n] : SSet.{0}) ⟶
    SimplicialObject.Augmented.drop.obj
      (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj
        (yo (WithInitial.of ⦋n⦌))) where
  app _ := TypeCat.ofHom fun x => (stdSimplex.objEquiv x : _)
  naturality _ _ _ := rfl

noncomputable def augHom (n : ℕ) :
    (SimplicialObject.trivAugmentation (Type)).obj (Δ[n] : SSet.{0}) ⟶
      AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj
        (yo (WithInitial.of ⦋n⦌)) where
  left := augLeft n
  right := TypeCat.ofHom fun _ => WithInitial.starInitial.to _
  w := rfl

noncomputable def ψ (n : ℕ) : trivAug (Δ[n] : SSet.{0}) ⟶ yo (WithInitial.of ⦋n⦌) :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.map (augHom n) ≫
    AugmentedSimplexCategory.equivAugmentedSimplicialObject.unitIso.inv.app _

lemma ψ_app (n d : ℕ) (x : (Δ[n] : SSet.{0}) _⦋d⦌) :
    (ψ n).app (op (WithInitial.of ⦋d⦌)) x = (stdSimplex.objEquiv x : _) := by
  simp only [yoneda_obj_obj, ψ, augHom, augLeft, SimplicialObject.Augmented.drop_obj,
    NatTrans.comp_app, AugmentedSimplexCategory.equivAugmentedSimplicialObject_inverse_map_app,
    AugmentedSimplexCategory.equivAugmentedSimplicialObject_unitIso_inv_app_app, Iso.app_inv,
    Iso.refl_inv, NatTrans.id_app, Functor.comp_obj, yoneda_obj_map, unop_id, Category.id_comp]
  rfl

noncomputable def coneφ :
    coneF (Δ[1] : SSet.{0}) ⟶ coneL ⋙ yo (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌) :=
  (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).map
    ((ψ 0, ψ 1) : (trivAug Δ[0], trivAug Δ[1]) ⟶ (yo _, yo _)) ≫ joinMap _ _

noncomputable def coneφ' : coneL.lan.obj (coneF (Δ[1] : SSet.{0})) ⟶
    yo (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌) :=
  ((coneL.lanAdjunction Type).homEquiv _ _).symm coneφ

lemma coneφ'_unit (p) (z) :
    coneφ'.app (coneL.obj p) ((coneL.lanUnit.app (coneF Δ[1])).app p z) = coneφ.app p z := by
  have h := (coneL.lanAdjunction Type).homEquiv_unit (coneF (Δ[1] : SSet.{0})) _ coneφ'
  rw [coneφ', Equiv.apply_symm_apply, Functor.lanAdjunction_unit] at h
  rw [h]
  rfl

noncomputable def coneDiag : leftCone (Δ[1] : SSet.{0}) ⟶ Δ[2] where
  app _ := TypeCat.ofHom fun x => stdSimplex.objEquiv.symm (coneφ'.app _ x : _)
  naturality _ _ _ := by
    ext x
    exact congrArg stdSimplex.objEquiv.symm (NatTrans.naturality_apply coneφ' _ x)

noncomputable def coneTri : (leftCone (Δ[1] : SSet.{0})) _⦋2⦌ :=
  ((coneL.lanUnit.app (coneF Δ[1])).app (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋1⦌)) : _)
    (pt₀, ι₀₁)

lemma coneDiag_coneTri : coneDiag.app _ coneTri = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
  change stdSimplex.objEquiv.symm (coneφ'.app _ ((coneL.lanUnit.app (coneF Δ[1])).app
    (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋1⦌)) (pt₀, ι₀₁))) = _
  rw [coneφ'_unit]
  change stdSimplex.objEquiv.symm (((ψ 0).app _ pt₀ ⊗ₘ (ψ 1).app _ ι₀₁ :
    WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌ ⟶ WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌)) = _
  rw [ψ_app, ψ_app]
  have h0 : stdSimplex.objEquiv pt₀ = 𝟙 ⦋0⦌ := Equiv.apply_symm_apply _ _
  have h1 : stdSimplex.objEquiv ι₀₁ = 𝟙 ⦋1⦌ := Equiv.apply_symm_apply _ _
  rw [h0, h1]
  exact congrArg stdSimplex.objEquiv.symm
    (AugmentedSimplexCategory.tensor_id (WithInitial.of ⦋0⦌) (WithInitial.of ⦋1⦌))

def missed : Fin 2 → Fin 4 := ![3, 0]

noncomputable def faceDiag (α : Fin 2) : leftCone (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  coneDiag ≫ stdSimplex.δ (missed α)

lemma faceDiag_ne (α : Fin 2) {d : ℕ} (x : (leftCone (Δ[1] : SSet.{0})) _⦋d⦌)
    (j : Fin (d + 1)) :
    (faceDiag α).app _ x j ≠ missed α :=
  Fin.succAbove_ne _ _

lemma faceDiag_coneTri (j : Fin 3) : (faceDiag 0).app _ coneTri j = j.castSucc := by
  change (SimplexCategory.δ (missed 0)).toOrderHom (coneDiag.app _ coneTri j) = _
  rw [coneDiag_coneTri]
  fin_cases j <;> rfl

end SSet.BicartesianInhabitants

namespace SSet.CategoricalPattern

def canonicalΔ₃ : CategoricalPattern (Δ[3] : SSet.{0}) :=
  edgePattern Δ[3] Set.univ (Set.subset_univ _)

theorem canonicalΔ₃_compatible (M : SSet.MarkedOver (Δ[3] : SSet.{0}) Unit) :
    canonicalΔ₃.compatible M :=
  compatible_canonical M

noncomputable def twoFaces : CategoricalPattern (Δ[3] : SSet.{0}) where
  markedEdges := {e | ¬ (e 0 = 0 ∧ e 1 = 3)}
  markedTriangles := {t | t ∈ (Δ[3] : SSet.{0}).degenerate 2 ∨ ¬ (t 0 = 0 ∧ t 2 = 3)}
  degenerate_subset_markedEdges e h h03 := by
    have he := degenerate_edge_eq' e h
    rw [h03.1, h03.2] at he
    exact absurd he (by decide)
  degenerate_subset_markedTriangles _ h := Or.inl h
  Index := Fin 2
  diagramBase _ := Δ[1]
  diagram := faceDiag
  diagram_edge_mem α e h03 := by
    fin_cases α
    · exact faceDiag_ne 0 e 1 h03.2
    · exact faceDiag_ne 1 e 0 h03.1
  diagram_triangle_mem α t := Or.inr fun h03 => by
    fin_cases α
    · exact faceDiag_ne 0 t 2 h03.2
    · exact faceDiag_ne 1 t 0 h03.1

theorem twoFaces_proper :
    stdSimplex.edge 3 0 3 (by decide) ∉ twoFaces.markedEdges ∧
      stdSimplex.triangle 0 1 3 (by decide) (by decide) ∉ twoFaces.markedTriangles := by
  refine ⟨fun h => h ⟨rfl, rfl⟩, fun h => ?_⟩
  rcases h with h | h
  · exact absurd (degenerate_triangle_eq _ h) (by decide)
  · exact h ⟨rfl, rfl⟩

theorem twoFaces_not_compatible_sharp :
    ¬ twoFaces.compatible ⟨Δ[3], 𝟙 _, fun _ => Set.univ, fun _ => Set.subset_univ _⟩ :=
  fun h => twoFaces_proper.1 (h _ (Set.mem_univ (stdSimplex.edge 3 0 3 (by decide))))

theorem twoFaces_compatible_flat :
    twoFaces.compatible
      ⟨Δ[3], 𝟙 _, fun _ => (Δ[3] : SSet.{0}).degenerate 1, fun _ => subset_rfl⟩ :=
  fun _ he => twoFaces.degenerate_subset_markedEdges he

theorem twoFaces_diagram_edge_mem_fails :
    ¬ ∀ (α : twoFaces.Index) (e : (leftCone (twoFaces.diagramBase α)) _⦋1⦌),
      (twoFaces.diagram α).app _ e ∈ (Δ[3] : SSet.{0}).degenerate 1 := by
  intro h
  have h' : ∀ (α : Fin 2) (e : (leftCone (Δ[1] : SSet.{0})) _⦋1⦌),
      (faceDiag α).app _ e ∈ (Δ[3] : SSet.{0}).degenerate 1 := h
  have hd := degenerate_edge_eq' _ (h' 0 ((leftCone (Δ[1] : SSet.{0})).δ 2 coneTri))
  rw [SimplicialObject.δ, NatTrans.naturality_apply] at hd
  have h0 := faceDiag_coneTri 0
  have h1 := faceDiag_coneTri 1
  change (faceDiag 0).app _ coneTri 0 = (faceDiag 0).app _ coneTri 1 at hd
  rw [h0, h1] at hd
  exact absurd hd (by decide)

theorem twoFaces_diagram_triangle_mem_fails :
    ¬ ∀ (α : twoFaces.Index) (t : (leftCone (twoFaces.diagramBase α)) _⦋2⦌),
      (twoFaces.diagram α).app _ t ∈ (Δ[3] : SSet.{0}).degenerate 2 := by
  intro h
  have h' : ∀ (α : Fin 2) (t : (leftCone (Δ[1] : SSet.{0})) _⦋2⦌),
      (faceDiag α).app _ t ∈ (Δ[3] : SSet.{0}).degenerate 2 := h
  have hd := degenerate_triangle_eq _ (h' 0 coneTri)
  rw [faceDiag_coneTri, faceDiag_coneTri, faceDiag_coneTri] at hd
  exact absurd hd (by decide)

end SSet.CategoricalPattern
