import Canon.AlgebraicTopology.SpectralSequence.BousfieldKan
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

noncomputable section

open CategoryTheory Limits AlgebraicTopology CosimplicialObject
open scoped Simplicial

namespace HT.Witnesses.AlgebraicTopology.SpectralSequence.BousfieldKan

/-- The Čech cosimplicial abelian group of the cover `Fin 2 → pt`:
`[n] ↦ ℤ^{(Fin (n + 1) → Fin 2)}`, with `f : [m] → [n]` acting by `g ↦ g (· ∘ f)`. -/
def cech : CosimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of ((Fin (n.len + 1) → Fin 2) → ℤ)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g x => g (x ∘ f.toOrderHom)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A finite sum of morphisms of abelian groups, on elements. -/
theorem hom_sum_apply {M N : AddCommGrpCat.{0}} {ι : Type} (s : Finset ι) (f : ι → (M ⟶ N))
    (x : M) : (∑ i ∈ s, f i).hom x = ∑ i ∈ s, (f i).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The Čech differential on functions: `(d g)(x) = Σᵢ (-1)ⁱ g (x ∘ δⁱ)`. -/
def dC (m : ℕ) (g : (Fin (m + 1) → Fin 2) → ℤ) : (Fin (m + 2) → Fin 2) → ℤ :=
  fun x => ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) * g (x ∘ Fin.succAbove i)

/-- The alternating coface sum of `cech` is `dC`. -/
theorem objD_hom (m : ℕ) (g : (Fin (m + 1) → Fin 2) → ℤ) :
    (AlternatingCofaceMapComplex.objD cech m).hom g = dC m g := by
  funext x
  refine (congrFun (hom_sum_apply Finset.univ
    (fun i : Fin (m + 2) => (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ cech i) g) x).trans ?_
  refine (Finset.sum_apply (M := fun _ : Fin (m + 2) → Fin 2 => ℤ) x Finset.univ
    (fun i : Fin (m + 2) => ((-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ cech i).hom g)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cech, CosimplicialObject.δ, SimplexCategory.δ]
  rfl

/-- The contracting homotopy of the Čech complex: `(h g)(x₀, …, x_m) = g (0, x₀, …, x_m)`. -/
def cone (m : ℕ) (g : (Fin (m + 2) → Fin 2) → ℤ) : (Fin (m + 1) → Fin 2) → ℤ :=
  fun x => g (Fin.cons 0 x)

/-- `g = d (h g) + h (d g)` in positive degrees. -/
theorem homotopy (m : ℕ) (g : (Fin (m + 2) → Fin 2) → ℤ) (x : Fin (m + 2) → Fin 2) :
    g x = dC m (cone m g) x + cone (m + 1) (dC (m + 1) g) x := by
  simp only [dC, cone]
  rw [Fin.sum_univ_succ (n := m + 2)]
  simp only [Fin.succAbove_zero, Fin.cons_comp_succ_succAbove, Fin.val_zero, pow_zero,
    one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Fin.cons_comp_succ]
  rw [Finset.sum_neg_distrib]
  have : ∀ i : Fin (m + 2), i.removeNth x = x ∘ i.succAbove := fun _ => rfl
  simp only [this]
  ring

/-- A cocycle of positive degree is a coboundary: `d g = 0 → g = d (h g)`. -/
theorem dC_cone (m : ℕ) (g : (Fin (m + 2) → Fin 2) → ℤ) (hg : dC (m + 1) g = 0) :
    dC m (cone m g) = g := by
  funext x
  rw [homotopy m g x, hg]
  simp [cone]

/-- In degree `0`, a cocycle is constant: `d g = 0` forces `g x = g 0`. -/
theorem eq_of_dC_zero (g : (Fin 1 → Fin 2) → ℤ) (hg : dC 0 g = 0) (x : Fin 1 → Fin 2) :
    g x = g fun _ => 0 := by
  have h := congrFun hg (Fin.cons 0 x)
  simp only [dC, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove_zero,
    Fin.cons_comp_succ, Fin.cons_comp_succ_succAbove, Pi.zero_apply] at h
  have h1 : ∀ y : Fin 0 → Fin 2, (Fin.cons 0 y : Fin 1 → Fin 2) = fun _ => 0 := by
    intro y
    funext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rfl
  rw [h1] at h
  simp at h
  linarith

/-- The constant functions are `0`-cocycles. -/
theorem dC_const (n : ℤ) : dC 0 (fun _ => n) = 0 := by
  funext x
  simp [dC, Fin.sum_univ_succ]

/-- The alternating coface complex of `cech`, indexed by `ℕ`. -/
abbrev cechComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  (alternatingCofaceMapComplex AddCommGrpCat.{0}).obj cech

/-- The differential of `cechComplex` is `dC`. -/
theorem cechComplex_d_hom (m : ℕ) (g : (Fin (m + 1) → Fin 2) → ℤ) :
    (cechComplex.d m (m + 1)).hom g = dC m g :=
  (congrArg (fun f : cechComplex.X m ⟶ cechComplex.X (m + 1) => f.hom g)
    (CochainComplex.of_d _ _ m)).trans (objD_hom m g)

/-- The Čech complex is exact in positive degrees. -/
theorem cechComplex_exactAt (m : ℕ) : cechComplex.ExactAt (m + 1) := by
  rw [HomologicalComplex.exactAt_iff' cechComplex m (m + 1) (m + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro g hg
  exact ⟨cone m g, (cechComplex_d_hom m (cone m g)).trans
    (dC_cone m g ((cechComplex_d_hom (m + 1) g).symm.trans hg))⟩

/-- The kernel of `d⁰` is `ℤ`, the constant functions. -/
def kerEquiv : (cechComplex.d 0 1).hom.ker ≃+ ℤ where
  toFun a := a.1 fun _ => 0
  invFun n := ⟨fun _ => n, AddMonoidHom.mem_ker.2 ((cechComplex_d_hom 0 _).trans (dC_const n))⟩
  left_inv a := by
    obtain ⟨a, ha⟩ := a
    have ha' : dC 0 a = 0 := (cechComplex_d_hom 0 a).symm.trans (AddMonoidHom.mem_ker.1 ha)
    refine Subtype.ext (funext fun x => ?_)
    exact (eq_of_dC_zero a ha' x).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `Ȟ⁰(Fin 2 → pt; ℤ) ≅ ℤ`. -/
def homologyZeroIso : cechComplex.homology 0 ≅ AddCommGrpCat.of ℤ :=
  cechComplex.homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (ShortComplex.asIsoHomologyπ _ (cechComplex.shape 0 0 (by simp))).symm ≪≫
    ShortComplex.cyclesIsoKernel _ ≪≫ AddCommGrpCat.kernelIsoKer _ ≪≫ kerEquiv.toAddCommGrpIso

/-- The Čech complex extended by zero to `ℤ`. -/
abbrev cechComplexZ : CochainComplex AddCommGrpCat.{0} ℤ :=
  cechComplex.extend ComplexShape.embeddingUpNat

/-- The `E₁`-page: the row `t` is the Čech complex `cechComplexZ`, in every row. -/
def page1 : HomologicalComplex AddCommGrpCat.{0} (ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)) where
  X pq := cechComplexZ.X pq.1
  d pq pq' := if pq.2 = pq'.2 then cechComplexZ.d pq.1 pq'.1 else 0
  shape pq pq' h := by
    split_ifs with hq
    · refine cechComplexZ.shape _ _ fun h' => h ?_
      change pq + ((1 : ℤ), (1 : ℤ) - 1) = pq'
      change pq.1 + 1 = pq'.1 at h'
      exact Prod.ext (by simpa using h') (by simpa using hq)
    · rfl
  d_comp_d' _ _ _ _ _ := by
    split_ifs <;> simp_all

/-- The homology of a row of `page1` is the homology of `cechComplexZ`. -/
def rowHomologyIso (p q : ℤ) : page1.homology (p, q) ≅ cechComplexZ.homology p :=
  page1.homologyIsoSc' (p - 1, q) (p, q) (p + 1, q)
      (ComplexShape.prev_eq' _ (Prod.ext (by simp) (by simp)))
      (ComplexShape.next_eq' _ (Prod.ext (by simp) (by simp))) ≪≫
    ShortComplex.homologyMapIso (S₁ := page1.sc' (p - 1, q) (p, q) (p + 1, q))
      (S₂ := cechComplexZ.sc' (p - 1) p (p + 1))
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [page1]; rfl) (by simp [page1]; rfl)) ≪≫
    (cechComplexZ.homologyIsoSc' (p - 1) p (p + 1) (by simp) (by simp)).symm

/-- A page with zero differentials and objects the homology of `page1`. -/
def zeroDiff (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{0} (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X pq := page1.homology pq
  d _ _ := 0

/-- The homology of `zeroDiff r` is its objects. -/
def zeroDiffHomologyIso (r : ℤ) (pq : ℤ × ℤ) : (zeroDiff r).homology pq ≅ page1.homology pq :=
  ((zeroDiff r).isoHomologyπ _ pq rfl rfl).symm ≪≫ (zeroDiff r).iCyclesIso pq _ rfl rfl

/-- The pages: `page1`, then `E₂ = H(E₁)` with zero differentials from page `2` on. -/
def pages (r : ℤ) : HomologicalComplex AddCommGrpCat.{0} (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) :=
  if h : r = 1 then cast (by rw [h]) page1 else zeroDiff r

/-- From page `2` on, the pages are `zeroDiff`. -/
theorem pages_of_ne {r : ℤ} (h : r ≠ 1) : pages r = zeroDiff r := dif_neg h

/-- `H(Eᵣ) ≅ H(E₁)` for `r ≥ 1`: the identity on page `1`, `zeroDiffHomologyIso` after. -/
def pagesHomologyIso (r : ℤ) (pq : ℤ × ℤ) : (pages r).homology pq ≅ page1.homology pq :=
  if h : r = 1 then eqToIso (by subst h; rfl)
  else eqToIso (by rw [pages_of_ne h]) ≪≫ zeroDiffHomologyIso r pq

/-- The spectral sequence: `E₁ = page1`, `Eᵣ = H(E₁)` with zero differentials for `r ≥ 2`. -/
def spectralSequence : CohomologicalSpectralSequence AddCommGrpCat.{0} 1 where
  page r _ := pages r
  iso r r' pq hrr' _ := pagesHomologyIso r pq ≪≫ eqToIso (by rw [pages_of_ne (by omega)]; rfl)

/-- `π_t = 𝟭` for every `t`: an abelian group `A` read as the spectrum `⋁ₜ Σᵗ HA`. -/
abbrev piId : ℤ → AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} := fun _ => 𝟭 _

/-- `E₁^{s,t} ≅ π_t` of the `s`-th level of `cech`, that is, `ℤ^{2^{s+1}}`. -/
def e₁Iso (s : ℕ) (t : ℤ) :
    (spectralSequence.page 1).X ((s : ℤ), -t) ≅ (piId t).obj (cech.obj ⦋s⦌) :=
  cechComplex.extendXIso ComplexShape.embeddingUpNat rfl

/-- `E₁^{s,t} = 0` for `s < 0`. -/
theorem isZero_page_one (p q : ℤ) (hp : p < 0) : IsZero ((spectralSequence.page 1).X (p, q)) :=
  cechComplex.isZero_extend_X _ p fun i h => by
    simp only [ComplexShape.embeddingUpNat_f] at h
    omega

/-- `d₁` is the alternating coface sum of the cosimplicial group `π_t cech`. -/
theorem d₁_eq (s : ℕ) (t : ℤ) :
    (spectralSequence.page 1).d ((s : ℤ), -t) (((s + 1 : ℕ) : ℤ), -t) =
      (e₁Iso s t).hom ≫
        AlternatingCofaceMapComplex.objD (((CosimplicialObject.whiskering AddCommGrpCat.{0}
          AddCommGrpCat.{0}).obj (piId t)).obj cech) s ≫
          (e₁Iso (s + 1) t).inv := by
  change (if -t = -t then cechComplexZ.d s (s + 1 : ℕ) else 0) = _
  rw [if_pos rfl]
  refine (cechComplex.extend_d_eq ComplexShape.embeddingUpNat (i := s) (j := s + 1)
    rfl rfl).trans ?_
  exact congrArg (fun f => _ ≫ f ≫ _) (CochainComplex.of_d (fun n => cech.obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD cech) s)

/-- `E₂^{s,t} ≅ Ȟ^s(Fin 2 → pt; ℤ)`, the homology of the Čech complex. -/
def e₂Iso (s : ℕ) (q : ℤ) : (spectralSequence.page 2).X ((s : ℤ), q) ≅ cechComplex.homology s :=
  rowHomologyIso s q ≪≫ cechComplex.extendHomologyIso ComplexShape.embeddingUpNat rfl

/-- The filtration of the abutment `ℤ`: `F⁰ = ℤ`, `Fˢ = 0` for `s ≥ 1`. -/
def filt (s : ℕ) : AddSubgroup ℤ := if s = 0 then ⊤ else ⊥

/-- `F⁰ = ℤ`. -/
theorem filt_zero : filt 0 = ⊤ := if_pos rfl

/-- `F^{s+1} = 0`. -/
theorem filt_succ (s : ℕ) : filt (s + 1) = ⊥ := if_neg s.succ_ne_zero

/-- `F^s / F^{s+1} ≃+ E₂^{s, n+s}`: `ℤ` for `s = 0`, `0` for `s ≥ 1`. -/
def eInftyIso (n : ℤ) (s : ℕ) :
    (filt s ⧸ (filt (s + 1)).addSubgroupOf (filt s)) ≃+
      (spectralSequence.page 2).X ((s : ℤ), -n - s) :=
  match s with
  | 0 =>
    (QuotientAddGroup.quotientAddEquivOfEq (by rw [filt_succ, AddSubgroup.bot_addSubgroupOf])).trans
      (QuotientAddGroup.quotientBot.trans ((AddEquiv.addSubgroupCongr (if_pos rfl)).trans
        (AddSubgroup.topEquiv.trans
          (homologyZeroIso.symm ≪≫ (e₂Iso 0 (-n - (0 : ℕ))).symm).addCommGroupIsoToAddEquiv)))
  | s + 1 =>
    have h₁ : Subsingleton (filt (s + 1) ⧸ (filt (s + 1 + 1)).addSubgroupOf (filt (s + 1))) := by
      have : Subsingleton (filt (s + 1)) := ⟨fun a b => Subtype.ext (by
        have ha : (a : ℤ) ∈ (⊥ : AddSubgroup ℤ) := filt_succ s ▸ a.2
        have hb : (b : ℤ) ∈ (⊥ : AddSubgroup ℤ) := filt_succ s ▸ b.2
        rw [AddSubgroup.mem_bot] at ha hb
        rw [ha, hb])⟩
      exact QuotientAddGroup.mk_surjective.subsingleton
    have h₂ : IsZero ((spectralSequence.page 2).X (((s + 1 : ℕ) : ℤ), -n - (s + 1 : ℕ))) :=
      ((cechComplex_exactAt s).isZero_homology).of_iso (e₂Iso (s + 1) _)
    (IsZero.iso (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of _)) h₂ :
      AddCommGrpCat.of (filt (s + 1) ⧸ (filt (s + 1 + 1)).addSubgroupOf (filt (s + 1))) ≅
        _).addCommGroupIsoToAddEquiv



/-- The witness is not degenerate: `d₁ : E₁^{0,t} → E₁^{1,t}` is not zero. -/
theorem bk_d₁_ne_zero (t : ℤ) :
    (spectralSequence.page 1).d (((0 : ℕ) : ℤ), -t) (((0 + 1 : ℕ) : ℤ), -t) ≠ 0 := by
  rw [d₁_eq 0 t]
  intro h
  have h' : AlternatingCofaceMapComplex.objD cech 0 = 0 := by
    have e : AlternatingCofaceMapComplex.objD cech 0 = (e₁Iso 0 t).inv ≫
        ((e₁Iso 0 t).hom ≫ AlternatingCofaceMapComplex.objD cech 0 ≫
          (e₁Iso (0 + 1) t).inv) ≫ (e₁Iso (0 + 1) t).hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    refine e.trans ((congrArg
      (fun f => (e₁Iso 0 t).inv ≫ f ≫ (e₁Iso (0 + 1) t).hom) h).trans ?_)
    simp
  have := congrFun ((objD_hom 0 fun x => (x 0 : ℤ)).symm.trans
    (congrArg (fun f => f.hom fun x => (x 0 : ℤ)) h')) ![1, 0]
  simp [dC, Fin.sum_univ_succ] at this
  have h1 : (-1 : ℤ) = 0 := this
  omega

end HT.Witnesses.AlgebraicTopology.SpectralSequence.BousfieldKan
