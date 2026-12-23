import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFiller
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.Segal.StarSections
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Relative products and coCartesian sections over stars

Let `w` be a map of the star with `m` rays to the base of an inner fibration `p`.  If every family
of vertices over the leaves is the end of `p`-coCartesian edges out of one vertex, and such edges
exhibit their source as a product relative to `p`, then evaluation of the coCartesian sections over
`w` at the leaves is a trivial fibration.  For a coCartesian fibration the functors associated to
the rays then exhibit the fibre at the centre as the product of the fibres at the leaves.

The simplices of the prism over a simplex that pass from one end to the other before its last vertex
are attached along inner horns, and the horns that remain, with one common face, are those in the
definition of a relative product.

## Main results

* `Checks.RelativeProductStars.exists_joint_lift`: homotopies with a common start on a boundary
  extend jointly.
* `Checks.RelativeProductStars.trivialFibrations_evalLeaves`: evaluation at the leaves.
* `Checks.RelativeProductStars.exists_isEquivalence_pi_lift`: the fibre at the centre as a product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SegalFiller SSet.EdgeExtension

namespace Checks.RelativeProductStars

variable {E S : SSet.{u}} {p : E ⟶ S} {n : ℕ}

/-- The part given at the start lies in every stage. -/
theorem start_le_stage (n j : ℕ) : start.{u} n ≤ stage n j := fun _ _ h => Or.inl h

/-- Over an inner fibration, a map on the part of a prism given at the start extends to the
simplices that change the first coordinate before the last vertex. -/
theorem exists_lift_stage [InnerFibration p] (g : (start (n + 1) : SSet.{u}) ⟶ E)
    (v : Δ[1] ⊗ Δ[n + 1] ⟶ S) (hv : g ≫ p = (start (n + 1)).ι ≫ v) (j : ℕ) (hj : j ≤ n + 1) :
    ∃ φ : (stage (n + 1) j : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE (start_le_stage (n + 1) j) ≫ φ = g ∧ φ ≫ p = (stage (n + 1) j).ι ≫ v := by
  induction j with
  | zero =>
    have h₀ : stage.{u} (n + 1) 0 ≤ start (n + 1) := by
      rintro m x (h | ⟨i, hi, -⟩)
      · exact h
      · exact absurd hi (Nat.not_lt_zero _)
    exact ⟨Subcomplex.homOfLE h₀ ≫ g, rfl, by rw [Category.assoc, hv]; rfl⟩
  | succ j ih =>
    obtain ⟨φ, hφ, hφv⟩ := ih (by omega)
    let i : Fin (n + 2) := ⟨j, by omega⟩
    have : HasLiftingProperty (Λ[n + 2, i.succ] : Subcomplex.{u} _).ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (Fin.succ_pos i)
        (Fin.lt_def.2 (by simp [i]; omega)))
    have sq : CommSq (Subcomplex.homOfLE (preimage_stage i).ge ≫
        (stage (n + 1) j).fromPreimage (prismSimplex i) ≫ φ) (Λ[n + 2, i.succ] : Subcomplex.{u} _).ι
          p (prismSimplex i ≫ v) := ⟨by rw [Category.assoc, Category.assoc, hφv]; rfl⟩
    have : Mono (prismSimplex.{u} i) := by
      have : ∀ m, Mono ((prismSimplex.{u} i).app m) := fun m =>
        (mono_iff_injective _).2 (prismSimplex_injective i m)
      exact NatTrans.mono_of_mono_app _
    obtain ⟨ψ, hψ, hψv, -⟩ := JoyalHorn.exists_glue (F := p) (stage (n + 1) j) (prismSimplex i) φ
      sq.lift (fun m y hy => (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
        ⟨y, (preimage_stage i).le m hy⟩).symm) v hφv sq.fac_right
    have h₁ : stage (n + 1) (j + 1) ≤
        stage (n + 1) j ⊔ Subcomplex.range (prismSimplex.{u} i) := by
      rintro m x (h | ⟨i', hi', h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : i'.val = j
        · obtain rfl : i' = i := Fin.ext he
          exact Or.inr h
        · exact Or.inl (Or.inr ⟨i', by omega, h⟩)
    refine ⟨Subcomplex.homOfLE h₁ ≫ ψ, ?_, by rw [Category.assoc, hψv]; rfl⟩
    rw [← hφ, ← hψ]
    rfl

/-- The last stage but one and the last simplex cover the prism. -/
theorem sup_range_eq_top (n : ℕ) :
    stage.{u} n n ⊔ Subcomplex.range (prismSimplex.{u} (Fin.last n)) = ⊤ := by
  refine top_unique (stage_eq_top.ge.trans ?_)
  rintro m x (h | ⟨i, hi, h⟩)
  · exact Or.inl (Or.inl h)
  · by_cases he : i = Fin.last n
    · exact Or.inr (he ▸ h)
    · exact Or.inl (Or.inr ⟨i, Fin.val_lt_last he, h⟩)

/-- The face opposite to the last vertex of the last simplex of a prism is the start of the
prism. -/
theorem last_face_prismSimplex (n : ℕ) : SSet.stdSimplex.δ (Fin.last (n + 1)) ≫
    prismSimplex.{u} (Fin.last n) = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst]
    ext d s
    refine SSet.stdSimplex.ext _ _ fun l => (prismSimplex_fst _ _ l).trans (if_pos ?_)
    change ((Fin.last (n + 1)).succAbove (SSet.stdSimplex.asOrderHom s l)).val ≤ n
    rw [Fin.succAbove_last]
    exact Nat.le_of_lt_succ (SSet.stdSimplex.asOrderHom s l).isLt
  · rw [Category.assoc, lift_snd, prismSimplex, lift_snd, ← Fin.succ_last,
      SSet.stdSimplex.δ_comp_σ_succ]

/-- The last edge of the last simplex of a prism is the edge over the last vertex. -/
theorem prismSimplex_last_edge (n : ℕ) : (prismSimplex.{u} (Fin.last n)).app (op ⦋1⦌)
    (SSet.stdSimplex.edge (n + 1) (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _)) =
      (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (Fin.last n)))).app _
        (SSet.yonedaEquiv (𝟙 Δ[1])) := by
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
    (SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_)
  · refine (prismSimplex_fst (m := op ⦋1⦌) _ _ l).trans ?_
    fin_cases l
    · exact if_pos (le_refl n)
    · exact if_neg (Nat.not_succ_le_self n)
  · refine (prismSimplex_snd (m := op ⦋1⦌) _ _ l).trans ?_
    fin_cases l
    · exact if_pos (le_refl n)
    · exact if_neg (Nat.not_succ_le_self n)

/-- **Homotopies with prescribed ends and a common start extend jointly** from the boundary of a
simplex, when their edges at the last vertex exhibit its source as a relative product. -/
theorem exists_joint_lift [InnerFibration p] {m k : ℕ} {c : (∂Δ[k + 1] : SSet.{u}) ⟶ E}
    {v₀ : Δ[k + 1] ⟶ S} (hc : c ≫ p = ∂Δ[k + 1].ι ≫ v₀)
    {a : Fin m → (Δ[1] ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ E)} {b : Fin m → (Δ[k + 1] ⟶ E)}
    {v : Fin m → (Δ[1] ⊗ Δ[k + 1] ⟶ S)}
    (ha₀ : ∀ i, lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ a i = c)
    (ha₁ : ∀ i, lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ a i = ∂Δ[k + 1].ι ≫ b i)
    (hav : ∀ i, a i ≫ p = Δ[1] ◁ ∂Δ[k + 1].ι ≫ v i)
    (hbv : ∀ i, b i ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ v i)
    (hv₀ : ∀ i, lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v i = v₀)
    (hprod : IsRelativeProduct p (c.app _ (boundaryVertex k (Fin.last (k + 1)))) fun i =>
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (boundaryVertex k (Fin.last (k + 1)))) ≫ a i)) :
    ∃ (ω : Δ[k + 1] ⟶ E) (l : Fin m → (Δ[1] ⊗ Δ[k + 1] ⟶ E)), ∂Δ[k + 1].ι ≫ ω = c ∧
      ω ≫ p = v₀ ∧ ∀ i, Δ[1] ◁ ∂Δ[k + 1].ι ≫ l i = a i ∧
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l i = ω ∧
          lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l i = b i ∧ l i ≫ p = v i := by
  choose g hg₁ hg₂ hgv using fun i => exists_desc_unionProd ∂Δ[k + 1] 1 horn_one_one_ι (a i) (b i)
    (v i) (ha₁ i) (hav i) (hbv i)
  choose φ hφ hφv using fun i => exists_lift_stage (g i) (v i) (hgv i) (k + 1) le_rfl
  have hle := start_le_stage.{u} (k + 1) (k + 1)
  have hφa : ∀ (i : Fin m) (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d)
      (y : (∂Δ[k + 1] : SSet.{u}).obj d)
      (h : ((s, y.1) : (Δ[1] ⊗ Δ[k + 1] : SSet.{u}).obj d) ∈ (stage (k + 1) (k + 1)).obj d),
      (φ i).app d ⟨(s, y.1), h⟩ = (a i).app d (s, y) := fun i d s y h => by
    rw [← hg₁ i, ← hφ i]
    rfl
  let P : (Δ[k + 2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[k + 1] := prismSimplex (Fin.last (k + 1))
  have hP : (stage (k + 1) (k + 1)).preimage P = (Λ[k + 2, Fin.last (k + 2)] : Subcomplex.{u} _) :=
    preimage_stage (Fin.last (k + 1))
  have hP₀ : SSet.stdSimplex.δ (Fin.last (k + 2)) ≫ P =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := last_face_prismSimplex (k + 1)
  let σ (i : Fin m) : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ E :=
    Subcomplex.homOfLE hP.ge ≫ (stage (k + 1) (k + 1)).fromPreimage P ≫ φ i
  have hσ : ∀ (i : Fin m) (d : SimplexCategoryᵒᵖ)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj d) (s : (Δ[1] : SSet.{u}).obj d)
      (y : (∂Δ[k + 1] : SSet.{u}).obj d),
      P.app d t.1 = (s, y.1) → (σ i).app d t = (a i).app d (s, y) := fun i d t s y h => by
    have h' : ((s, y.1) : (Δ[1] ⊗ Δ[k + 1] : SSet.{u}).obj d) ∈ (stage (k + 1) (k + 1)).obj d :=
      h ▸ hP.ge _ t.2
    refine Eq.trans ?_ (hφa i d s y h')
    exact congrArg ((φ i).app d) (Subtype.ext h)
  have hσ₁ : ∀ i, (σ i).app (op ⦋1⦌) (lastEdge k) = SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (const (boundaryVertex k (Fin.last (k + 1)))) ≫ a i) := fun i =>
    hσ i _ (lastEdge k) (SSet.yonedaEquiv (𝟙 Δ[1]))
      ((const (boundaryVertex k (Fin.last (k + 1))) : (Δ[1] : SSet.{u}) ⟶ _).app _
        (SSet.yonedaEquiv (𝟙 Δ[1]))) (prismSimplex_last_edge (k + 1))
  have hσ₀ : ∀ (i : Fin m) (d : SimplexCategoryᵒᵖ) (s : (∂Δ[k + 1] : SSet.{u}).obj d)
      (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj d),
      t.1 = (SSet.stdSimplex.δ (Fin.last (k + 2))).app d s.1 → (σ i).app d t = c.app d s :=
    fun i d s t hst => by
      rw [← ha₀ i]
      refine hσ i d t _ s ((congrArg (P.app d) hst).trans ?_)
      exact congrArg (fun f => f.app d s.1) hP₀
  obtain ⟨ω, hω, hωv, hσ'⟩ := hprod k c σ v₀ (fun i => P ≫ v i)
    (fun z hz => congrArg (c.app _) (Subtype.ext hz)) hσ₁ hσ₀ hc.symm
    (fun i => by rw [Category.assoc, Category.assoc, hφv]; rfl)
    fun i => by rw [← Category.assoc, hP₀, hv₀]
  choose τ hτ hτv hτω using hσ'
  have : Mono P := by
    have : ∀ m, Mono (P.app m) := fun m =>
      (mono_iff_injective _).2 (prismSimplex_injective _ m)
    exact NatTrans.mono_of_mono_app _
  choose ψ hψ hψv hψτ using fun i => JoyalHorn.exists_glue (F := p) (stage (k + 1) (k + 1)) P (φ i)
    (τ i) (fun m y hy => (ConcreteCategory.congr_hom (NatTrans.congr_app (hτ i) m)
      ⟨y, hP.le m hy⟩).symm) (v i) (hφv i) (hτv i)
  have htop := sup_range_eq_top.{u} (k + 1)
  let l (i : Fin m) : Δ[1] ⊗ Δ[k + 1] ⟶ E :=
    Subcomplex.lift (𝟙 _) (fun d x _ => htop.ge d (Set.mem_univ x)) ≫ ψ i
  have hPl : ∀ i, P ≫ l i = τ i := fun i => (hψτ i).symm ▸ rfl
  refine ⟨ω, l, hω, hωv, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← hg₁ i, ← hφ i, ← hψ i]
    rfl
  · rw [← hP₀, Category.assoc, hPl, hτω]
  · have h := lift (const hornOneVertex) (𝟙 (Δ[k + 1] : SSet.{u})) ≫= hg₂ i
    rw [lift_snd_assoc, Category.id_comp, ← hφ i, ← hψ i] at h
    refine Eq.trans ?_ h
    ext d z
    rfl
  · rw [Category.assoc, hψv]
    rfl

section Star

open InfinityCat.Star

variable {m : ℕ} {w : Star.{u} m ⟶ S}

/-- Homotopies with a common start that extend the family of a map to the sections, with
coCartesian components, give an extension of this map with prescribed leaves. -/
theorem exists_sections_extension [Quasicategory S] (hp : InnerFibration p) {T : SSet.{u}}
    (A : T.Subcomplex) (a : (A : SSet.{u}) ⟶ Star.sections p w)
    (b : T ⟶ ∏ᶜ fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) (ω : T ⟶ E)
    (G : Fin m → (T ⊗ Δ[1] ⟶ E)) (hω : A.ι ≫ ω = lift (SSet.const (centre m)) (𝟙 _) ≫ family a)
    (hωp : ω ≫ p = SSet.const (w.app _ (centre m)))
    (hG : ∀ i, A.ι ▷ Δ[1] ≫ G i = alongRay (family a) i) (hG₀ : ∀ i, ι₀ ≫ G i = ω)
    (hG₁ : ∀ i, ι₁ ≫ G i = b ≫ Pi.π (fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) i ≫
      (fibre p (w.app _ (leaf i))).ι)
    (hGp : ∀ i, G i ≫ p = snd _ _ ≫ ray i ≫ w)
    (hGc : ∀ i t, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ G i))) :
    ∃ l : T ⟶ Star.sections p w, A.ι ≫ l = a ∧ l ≫ evalLeaves p w = b := by
  let φ := desc ω G hG₀
  have hray : ∀ i, alongRay φ i = G i := ray_desc ω G hG₀
  obtain ⟨l, hl⟩ := exists_sections_hom hp φ
    (comp_eq_fst_comp (by rw [centre_desc, hωp]) fun i => by rw [hray, hGp])
    fun i t => (hray i).symm ▸ hGc i t
  refine ⟨l, sections_hom_ext ?_, Pi.hom_ext _ _ fun i => ?_⟩
  · rw [family_precomp, hl]
    refine hom_ext ?_ fun i => ?_
    · rw [← hω, lift_whiskerLeft_assoc, ← centre_desc ω G hG₀, ← Category.assoc (Subfunctor.ι _)]
      congr 1
    · refine Eq.trans ?_ (hG i)
      rw [← hray]
      simp only [alongRay, ← Category.assoc]
      congr 1
  · rw [← cancel_mono (fibre p (w.app _ (leaf i))).ι, evalLeaves, Category.assoc l, Pi.lift_π,
      Category.assoc, comp_evalVertex_ι, hl, ← ι₁_alongRay, hray, hG₁, Category.assoc]

/-- Evaluation of the coCartesian sections over a star at its leaves is a trivial fibration, when
every family of vertices over the leaves is the end of coCartesian edges out of one vertex, and
such edges exhibit their source as a relative product. -/
theorem trivialFibrations_evalLeaves [Quasicategory S] (hp : InnerFibration p)
    (hex : ∀ c : Fin m → E _⦋0⦌, (∀ i, p.app _ (c i) = w.app _ (leaf i)) →
      ∃ (x : E _⦋0⦌) (e : Fin m → E _⦋1⦌), p.app _ x = w.app _ (centre m) ∧ ∀ i, E.δ 1 (e i) = x ∧
        E.δ 0 (e i) = c i ∧ p.app _ (e i) = w.app _ (rayEdge i).edge ∧ IsCoCartesianEdge p (e i))
    (hprod : ∀ (x : E _⦋0⦌) (e : Fin m → E _⦋1⦌), p.app _ x = w.app _ (centre m) →
      (∀ i, E.δ 1 (e i) = x ∧ p.app _ (e i) = w.app _ (rayEdge i).edge ∧
        IsCoCartesianEdge p (e i)) → IsRelativeProduct p x e) :
    trivialFibrations (evalLeaves p w) := by
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {a b} sq => ?_⟩
  suffices h : ∃ l, ∂Δ[k].ι ≫ l = a ∧ l ≫ evalLeaves p w = b from
    let ⟨l, h₁, h₂⟩ := h
    ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  let B (i : Fin m) := b ≫ Pi.π (fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) i ≫
    (fibre p (w.app _ (leaf i))).ι
  have hB : ∀ i, B i ≫ p = SSet.const (w.app _ (leaf i)) := fun i => by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  cases k with
  | zero =>
    have hemp : ∀ {d : SimplexCategoryᵒᵖ}, (∂Δ[0] : SSet.{u}).obj d → False := fun y =>
      y.2 fun _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    obtain ⟨x, e, hx, he⟩ := hex (fun i => (B i).app _ v₀) fun i =>
      (congrArg (fun f => f.app (op ⦋0⦌) v₀) (hB i)).trans (SSet.const_app_vertex _ _)
    refine exists_sections_extension hp ∂Δ[0] a b (SSet.const x)
      (fun i => snd _ _ ≫ SSet.yonedaEquiv.symm (e i)) ?_ ?_ (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) fun i t => ?_
    · ext
    · rw [const_comp, hx]
    · ext d y
      exact (hemp y.1).elim
    · rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, (he i).1]
    · rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, (he i).2.1, ← const_comp]
      exact (congrArg (· ≫ B i) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
        (Category.id_comp _)
    · rw [Category.assoc, yonedaEquiv_symm_comp, (he i).2.2.1, ← yonedaEquiv_symm_comp]
      exact congrArg (fun f => snd _ _ ≫ f ≫ w) (Equiv.symm_apply_apply _ _)
    · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact (he i).2.2.2
  | succ k =>
    let c := lift (SSet.const (centre m)) (𝟙 _) ≫ family a
    let α (i : Fin m) := lift (snd Δ[1] (∂Δ[k + 1] : SSet.{u})) (fst _ _) ≫ alongRay (family a) i
    let z : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex k (Fin.last (k + 1))
    have hswap : ∀ i, lift (𝟙 Δ[1]) (SSet.const z) ≫ α i =
        lift (SSet.const z) (𝟙 Δ[1]) ≫ alongRay (family a) i := fun i => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    have hc : c ≫ p = ∂Δ[k + 1].ι ≫ SSet.const (w.app _ (centre m)) := by
      rw [Category.assoc, family_comp, lift_fst_assoc, const_comp, comp_const]
    have hα₀ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ α i = c := fun i => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact ι₀_alongRay _ i
    have hα₁ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ α i =
        ∂Δ[k + 1].ι ≫ B i := fun i => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      refine (ι₁_alongRay _ i).trans ?_
      rw [← comp_evalVertex_ι, ← sq.w_assoc, evalLeaves, Pi.lift_π_assoc]
    have hαp : ∀ i, α i ≫ p = Δ[1] ◁ ∂Δ[k + 1].ι ≫ fst _ _ ≫ ray i ≫ w := fun i => by
      rw [Category.assoc, Category.assoc, family_comp, lift_fst_assoc, Category.assoc,
        lift_snd_assoc, whiskerLeft_fst_assoc]
    have hBp : ∀ i, B i ≫ p = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        fst Δ[1] Δ[k + 1] ≫ ray i ≫ w := fun i => by
      rw [hB, lift_fst_assoc, const_comp, NatTrans.comp_app_apply, ray_app_one]
    have h₀ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        fst Δ[1] Δ[k + 1] ≫ ray i ≫ w = SSet.const (w.app _ (centre m)) := fun i => by
      rw [lift_fst_assoc, const_comp, NatTrans.comp_app_apply, ray_app_zero]
    have hprod' : IsRelativeProduct p (c.app _ z) fun i =>
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ α i) := by
      refine hprod _ _ ?_ fun i => ⟨?_, ?_, ?_⟩
      · exact (congrArg (fun f => f.app (op ⦋0⦌) z) hc).trans (SSet.const_app_vertex _ _)
      · rw [hswap, δ_one_component, ι₀_alongRay]
      · rw [hswap, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, family_comp,
          lift_fst_assoc, Category.assoc, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
        rfl
      · rw [hswap]
        exact isCoCartesianEdge_component_family a i z
    obtain ⟨ω, l, hω, hωp, hl⟩ := exists_joint_lift hc hα₀ hα₁ hαp hBp h₀ hprod'
    have hG : ∀ i, ∂Δ[k + 1].ι ▷ Δ[1] ≫ lift (snd Δ[k + 1] Δ[1]) (fst _ _) ≫ l i =
        alongRay (family a) i := fun i => by
      have e : ∂Δ[k + 1].ι ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
          lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ ∂Δ[k + 1].ι := by
        ext <;> simp
      rw [reassoc_of% e, (hl i).1, ← Category.assoc]
      refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
      ext <;> simp
    refine exists_sections_extension hp ∂Δ[k + 1] a b ω
      (fun i => lift (snd Δ[k + 1] Δ[1]) (fst _ _) ≫ l i) hω hωp hG (fun i => ?_) (fun i => ?_)
      (fun i => ?_) fun i t => ?_
    · rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
      exact (hl i).2.1
    · rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
      exact (hl i).2.2.1
    · rw [Category.assoc, (hl i).2.2.2, lift_fst_assoc]
    · have := isCoCartesianEdge_component_family a i ⟨t, by
        rw [boundary_obj_eq_univ 0 (k + 1)]; trivial⟩
      rw [← hG, lift_whiskerRight_assoc] at this
      exact this

/-- **The fibre at the centre as a product.**  If evaluation of the coCartesian sections over a star
at its leaves is a trivial fibration, the functors associated to the rays are jointly an
equivalence. -/
theorem exists_isEquivalence_pi_lift [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hl : trivialFibrations (evalLeaves p w)) {v : S _⦋0⦌} {c : Fin m → S _⦋0⦌}
    (e : ∀ i, Edge v (c i)) (hv : w.app _ (centre m) = v) (hc : ∀ i, w.app _ (leaf i) = c i)
    (he : ∀ i, w.app _ (rayEdge i).edge = (e i).edge) :
    ∃ F : ∀ i, (fibre p v : SSet.{u}) ⟶ fibre p (c i),
      (∀ i, IsAssociatedFunctor p (e i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  subst hv
  obtain rfl : (fun i => w.app _ (leaf i)) = c := funext hc
  obtain rfl : (fun i => (rayEdge i).map w) = e := funext fun i => Edge.ext (he i)
  have hcentre := trivialFibrations_evalVertex_centre (w := w) hp
  have := hp.1
  let s := trivialFibrationSection hcentre
  have hs : s ≫ evalVertex p w (centre m) = 𝟙 _ := trivialFibrationSection_comp hcentre
  have h : s ≫ evalLeaves p w = Pi.lift fun i => s ≫ evalVertex p w (leaf i) :=
    Pi.hom_ext _ _ fun i => by rw [evalLeaves, Category.assoc, Pi.lift_π, Pi.lift_π]
  refine ⟨fun i => s ≫ evalVertex p w (leaf i), fun i => ⟨alongRay (family s) i,
    ⟨?_, isCoCartesianEdge_component_family s i⟩, ?_, ?_⟩, h ▸ isEquivalence_spanMap hcentre hl⟩
  · rw [Category.assoc, family_comp, lift_fst_assoc, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) ((Equiv.symm_apply_apply _ _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (SSet.yonedaEquiv_comp (ray i) w)))
  · rw [ι₀_alongRay, ← comp_evalVertex_ι, reassoc_of% hs]
  · rw [ι₁_alongRay, ← comp_evalVertex_ι, Category.assoc]

end Star

end Checks.RelativeProductStars
