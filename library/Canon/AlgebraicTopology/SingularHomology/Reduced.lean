import Canon.AlgebraicTopology.DeltaComplex.Basic
import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.Augment
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

namespace TopCat

variable (R : Type u) [CommRing R]

def singularAugmentation (X : TopCat.{u}) :
    ((toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R R :=
  Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0)
    fun _ ↦ 𝟙 (ModuleCat.of R R)

@[reassoc (attr := simp)]
lemma ιChainComplex_singularAugmentation (X : TopCat.{u}) (x : (toSSet.obj X) _⦋0⦌) :
    (toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) x ≫ singularAugmentation R X = 𝟙 _ :=
  Cofan.IsColimit.fac _ _ x

def augmentedSingularChainComplex (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.augment ((toSSet.obj X).chainComplex (ModuleCat.of R R))
    (singularAugmentation R X) (by
      refine SSet.chainComplex_hom_ext fun x ↦ ?_
      simp only [SSet.ιChainComplex_d_assoc, Nat.reduceAdd, Int.reduceNeg, Fin.sum_univ_two,
        Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.mod_succ, pow_one,
        neg_smul, Preadditive.add_comp, ιChainComplex_singularAugmentation, Preadditive.neg_comp,
        add_neg_cancel, comp_zero])

def reducedSingularHomology (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (augmentedSingularChainComplex R X).homology (n + 1)

variable {R} in
def augmentedSingularChainMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    augmentedSingularChainComplex R X ⟶ augmentedSingularChainComplex R Y where
  f
    | 0 => 𝟙 (ModuleCat.of R R)
    | n + 1 => (SSet.chainComplexMap (toSSet.map f) (ModuleCat.of R R)).f n
  comm' := by
    rintro i j (rfl : j + 1 = i)
    rcases j with _ | j
    · change (SSet.chainComplexMap (toSSet.map f) (ModuleCat.of R R)).f 0 ≫
        singularAugmentation R Y = singularAugmentation R X ≫ 𝟙 _
      refine SSet.chainComplex_hom_ext fun x ↦ ?_
      simp only [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_singularAugmentation,
        Category.comp_id]
    · exact (SSet.chainComplexMap (toSSet.map f) (ModuleCat.of R R)).comm (j + 1) j

variable {R} in
def reducedSingularHomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    reducedSingularHomology R X n ⟶ reducedSingularHomology R Y n :=
  HomologicalComplex.homologyMap (augmentedSingularChainMap f) _

namespace Homotopy

variable {X Y : TopCat.{u}} {f g : X ⟶ Y}

def prismOperator (F : TopCat.Homotopy f g) (n : ℕ) :
    ((singularChainComplex R).obj X).X n ⟶ ((singularChainComplex R).obj Y).X (n + 1) :=
  -(F.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom n (n + 1)

end Homotopy

structure SingularChainGluing (X : TopCat.{u}) (n : ℕ) where
  m : ℕ
  sign : Fin m → ℤˣ
  simplex : Fin m → SingularSimplex X n
  Paired : Fin m × Fin (n + 1) → Fin m × Fin (n + 1) → Prop
  paired_symm {a b} : Paired a b → Paired b a
  paired_unique {a b c} : Paired a b → Paired a c → b = c
  face_eq {a b} : Paired a b → ∀ t : stdSimplex ℝ (Fin n),
    simplex a.1 (stdSimplex.map a.2.succAbove t) = simplex b.1 (stdSimplex.map b.2.succAbove t)
  sign_opp {a b} : Paired a b → sign a.1 * (-1) ^ (a.2 : ℕ) = -(sign b.1 * (-1) ^ (b.2 : ℕ))
  maximal (a b) : a ≠ b → (∀ c, ¬ Paired a c) → (∀ c, ¬ Paired b c) →
    (∀ t : stdSimplex ℝ (Fin n),
      simplex a.1 (stdSimplex.map a.2.succAbove t) = simplex b.1 (stdSimplex.map b.2.succAbove t)) →
    sign a.1 * (-1) ^ (a.2 : ℕ) = -(sign b.1 * (-1) ^ (b.2 : ℕ)) → n = 0

namespace SingularChainGluing

variable {X : TopCat.{u}} {n : ℕ} (G : SingularChainGluing X n)

abbrev Realization : Type :=
  Quot fun p q : (Σ _ : Fin G.m, stdSimplex ℝ (Fin (n + 1))) ↦
    ∃ a b, G.Paired a b ∧ ∃ t : stdSimplex ℝ (Fin n),
      p = ⟨a.1, stdSimplex.map a.2.succAbove t⟩ ∧ q = ⟨b.1, stdSimplex.map b.2.succAbove t⟩

def realizationMap : C(G.Realization, X) where
  toFun := Quot.lift (fun p ↦ G.simplex p.1 p.2) (by
    rintro _ _ ⟨a, b, h, t, rfl, rfl⟩
    exact G.face_eq h t)
  continuous_toFun :=
    continuous_quot_lift _ (continuous_sigma fun i ↦ (G.simplex i).continuous)

def ι (i : Fin G.m) : C(stdSimplex ℝ (Fin (n + 1)), G.Realization) :=
  ⟨fun t ↦ Quot.mk _ ⟨i, t⟩, continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ ↦ _))⟩

def deltaComplexStructure : Topology.DeltaComplexStructure G.Realization :=
  let supp (N : ℕ) (x : stdSimplex ℝ (Fin N)) : Finset (Fin N) := Finset.univ.filter (0 < x ·)
  let prof (N : ℕ) (x : stdSimplex ℝ (Fin N)) (j : ℕ) : ℝ :=
    if h : j < (supp N x).card then x ((supp N x).orderEmbOfFin rfl ⟨j, h⟩) else 0
  have map_self {N M : ℕ} (f : Fin N ↪ Fin M) (t : stdSimplex ℝ (Fin N)) (u : Fin N) :
      stdSimplex.map f t (f u) = t u := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single u]
    · exact fun b hb hbu ↦ absurd (f.injective (Finset.mem_filter.1 hb).2) hbu
    · intro hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_true_eq_false] at hu
  have map_notMem {N M : ℕ} (f : Fin N → Fin M) (t : stdSimplex ℝ (Fin N)) (v : Fin M)
      (hv : v ∉ Set.range f) : stdSimplex.map f t v = 0 := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun u hu ↦ absurd ⟨u, (Finset.mem_filter.1 hu).2⟩ hv
  have supp_map {N M : ℕ} (f : Fin N ↪ Fin M) (t : stdSimplex ℝ (Fin N)) :
      supp M (stdSimplex.map f t) = (supp N t).map f := by
    ext v
    by_cases hv : v ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hv
      rw [Finset.mem_map' f, Finset.mem_filter, Finset.mem_filter, map_self]
      simp only [Finset.mem_univ, true_and]
    · rw [Finset.mem_filter, map_notMem f t v hv, Finset.mem_map]
      simp only [lt_self_iff_false, and_false, false_iff, not_exists, not_and]
      exact fun u _ hu ↦ hv ⟨u, hu⟩
  have oe_map {N M k : ℕ} (f : Fin N ↪o Fin M) (S : Finset (Fin N)) (hS : S.card = k)
      (hS' : (S.map f.toEmbedding).card = k) (j : Fin k) :
      (S.map f.toEmbedding).orderEmbOfFin hS' j = f (S.orderEmbOfFin hS j) :=
    (congrFun (Finset.orderEmbOfFin_unique hS' (f := fun j ↦ f (S.orderEmbOfFin hS j))
      (fun j ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      (f.strictMono.comp (S.orderEmbOfFin hS).strictMono)) j).symm
  have prof_map {N M : ℕ} (f : Fin N ↪o Fin M) (t : stdSimplex ℝ (Fin N)) :
      prof M (stdSimplex.map f t) = prof N t := by
    funext j
    have hs : supp M (stdSimplex.map f t) = (supp N t).map f.toEmbedding :=
      supp_map f.toEmbedding t
    have hc : (supp M (stdSimplex.map f t)).card = (supp N t).card := by
      rw [hs, Finset.card_map]
    by_cases hj : j < (supp N t).card
    · have hj' : j < (supp M (stdSimplex.map f t)).card := by rw [hc]; exact hj
      simp only [prof, dif_pos hj', dif_pos hj]
      have key : ∀ (S : Finset (Fin M)) (_ : S = (supp N t).map f.toEmbedding) (h : j < S.card),
          stdSimplex.map f t (S.orderEmbOfFin rfl ⟨j, h⟩) =
            t ((supp N t).orderEmbOfFin rfl ⟨j, hj⟩) := by
        rintro S rfl h
        rw [oe_map f (supp N t) (Finset.card_map _).symm rfl]
        exact (map_self f.toEmbedding t _).trans
          (congrArg t (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl))
      exact key _ hs _
    · have hj' : ¬j < (supp M (stdSimplex.map f t)).card := by rw [hc]; exact hj
      simp only [prof, dif_neg hj', dif_neg hj]
  have supp_univ {N : ℕ} {t : stdSimplex ℝ (Fin N)} (ht : ∀ i, 0 < t i) :
      supp N t = Finset.univ := by
    ext
    simp only [supp, Finset.mem_filter, Finset.mem_univ, ht, true_and]
  have eq_of_prof {k : ℕ} {t s : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ i, 0 < t i)
      (hs : ∀ i, 0 < s i) (h : prof _ t = prof _ s) : t = s := by
    have pos {t : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ i, 0 < t i) (j : Fin (k + 1)) :
        prof _ t j = t j := by
      have hc : (supp _ t).card = k + 1 := by
        rw [supp_univ ht, Finset.card_univ, Fintype.card_fin]
      have hj : (j : ℕ) < (supp _ t).card := by rw [hc]; exact j.2
      simp only [prof, dif_pos hj]
      have hid := Finset.orderEmbOfFin_unique hc (f := id)
        (fun _ ↦ by rw [supp_univ ht]; exact Finset.mem_univ _) strictMono_id
      exact congrArg t (((Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (i := ⟨j, hj⟩) (j := j)
        (h := rfl) (h' := hc)).2 rfl).trans (congrFun hid j).symm)
    ext j
    rw [← pos ht, ← pos hs, h]
  have exists_map {N k : ℕ} (x : stdSimplex ℝ (Fin N)) (hk : (supp N x).card = k + 1) :
      ∃ t : stdSimplex ℝ (Fin (k + 1)), (∀ i, 0 < t i) ∧
        stdSimplex.map ((supp N x).orderEmbOfFin hk) t = x := by
    set e := (supp N x).orderEmbOfFin hk
    have hpos : ∀ i, 0 < x (e i) := fun i ↦
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (supp N x) hk i)).2
    have hsum : ∑ i, x (e i) = 1 := by
      rw [← x.2.2]
      change ∑ i, x (e.toEmbedding i) = ∑ v, x v
      rw [← Finset.sum_map Finset.univ e.toEmbedding x, Finset.map_orderEmbOfFin_univ]
      exact Finset.sum_filter_of_ne fun v _ h ↦ lt_of_le_of_ne (stdSimplex.zero_le x v) h.symm
    refine ⟨⟨fun i ↦ x (e i), fun i ↦ (hpos i).le, hsum⟩, hpos, ?_⟩
    ext v
    by_cases hv : v ∈ supp N x
    · rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (supp N x) hk] at hv
      obtain ⟨i, rfl⟩ := hv
      exact map_self e.toEmbedding _ i
    · rw [map_notMem _ _ _ (by rwa [Finset.range_orderEmbOfFin])]
      exact (le_antisymm (not_lt.1 fun h ↦ hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        (stdSimplex.zero_le x v)).symm
  let R (p q : Fin G.m × Finset (Fin (n + 1))) : Prop :=
    ∃ a b, G.Paired a b ∧ ∃ U : Finset (Fin n),
      p = (a.1, U.map (Fin.succAboveOrderEmb a.2).toEmbedding) ∧
        q = (b.1, U.map (Fin.succAboveOrderEmb b.2).toEmbedding)
  have card_eq {p q} (h : Relation.EqvGen R p q) : p.2.card = q.2.card := by
    induction h with
    | rel _ _ h =>
      obtain ⟨a, b, -, U, rfl, rfl⟩ := h
      simp only [Finset.card_map]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have mk_eq {k : ℕ} {p q} (h : Relation.EqvGen R p q) (hp : p.2.card = k + 1)
      (hq : q.2.card = k + 1) (t : stdSimplex ℝ (Fin (k + 1))) :
      G.ι p.1 (stdSimplex.map (p.2.orderEmbOfFin hp) t) =
        G.ι q.1 (stdSimplex.map (q.2.orderEmbOfFin hq) t) := by
    induction h with
    | rel _ _ h =>
      obtain ⟨a, b, hab, U, rfl, rfl⟩ := h
      have hU : U.card = k + 1 := by simpa only [Finset.card_map] using hp
      have e (c : Fin G.m × Fin (n + 1))
          (hc : (U.map (Fin.succAboveOrderEmb c.2).toEmbedding).card = k + 1) :
          stdSimplex.map ((U.map (Fin.succAboveOrderEmb c.2).toEmbedding).orderEmbOfFin hc) t =
            stdSimplex.map c.2.succAbove (stdSimplex.map (U.orderEmbOfFin hU) t) := by
        rw [stdSimplex.map_comp_apply]
        congr 1
        funext j
        exact oe_map (Fin.succAboveOrderEmb c.2) U hU hc j
      rw [e a hp, e b hq]
      exact Quot.sound ⟨a, b, hab, _, rfl, rfl⟩
    | refl => rfl
    | symm _ _ _ ih => exact (ih hq hp).symm
    | trans _ r _ h₁ _ ih₁ ih₂ =>
      have hr : r.2.card = k + 1 := (card_eq h₁).symm.trans hp
      exact (ih₁ hp hr).trans (ih₂ hr hq)
  let inv : G.Realization → Quot R × (ℕ → ℝ) :=
    Quot.lift (fun p ↦ (Quot.mk R (p.1, supp _ p.2), prof _ p.2)) (by
      rintro _ _ ⟨a, b, hab, t, rfl, rfl⟩
      refine Prod.ext (Quot.sound ⟨a, b, hab, supp _ t, ?_, ?_⟩) ?_
      · exact Prod.ext rfl (supp_map (Fin.succAboveOrderEmb a.2).toEmbedding t)
      · exact Prod.ext rfl (supp_map (Fin.succAboveOrderEmb b.2).toEmbedding t)
      · exact (prof_map (Fin.succAboveOrderEmb a.2) t).trans
          (prof_map (Fin.succAboveOrderEmb b.2) t).symm)
  let card : Quot R → ℕ := Quot.lift (fun p ↦ p.2.card) fun _ _ h ↦ card_eq (.rel _ _ h)
  have card_out {k : ℕ} (c : {c : Quot R // card c = k + 1}) : c.1.out.2.card = k + 1 :=
    (congrArg card (Quot.out_eq c.1)).trans c.2
  let charMap (k : ℕ) (c : {c : Quot R // card c = k + 1}) :
      C(stdSimplex ℝ (Fin (k + 1)), G.Realization) :=
    (G.ι c.1.out.1).comp
      ⟨stdSimplex.map (c.1.out.2.orderEmbOfFin (card_out c)), stdSimplex.continuous_map _⟩
  have charMap_mk {k : ℕ} (p : Fin G.m × Finset (Fin (n + 1))) (hp : p.2.card = k + 1)
      (t : stdSimplex ℝ (Fin (k + 1))) :
      charMap k ⟨Quot.mk R p, hp⟩ t = G.ι p.1 (stdSimplex.map (p.2.orderEmbOfFin hp) t) :=
    mk_eq (Quot.eqvGen_exact (Quot.out_eq (Quot.mk R p))) _ _ t
  have inv_charMap {k : ℕ} (c : {c : Quot R // card c = k + 1}) {t : stdSimplex ℝ (Fin (k + 1))}
      (ht : ∀ i, 0 < t i) : inv (charMap k c t) = (c.1, prof _ t) := by
    refine Prod.ext ((congrArg (fun S ↦ Quot.mk R (c.1.out.1, S)) ?_).trans (Quot.out_eq c.1))
      (prof_map _ t)
    refine (supp_map (c.1.out.2.orderEmbOfFin (card_out c)).toEmbedding t).trans ?_
    rw [supp_univ ht]
    exact Finset.map_orderEmbOfFin_univ _ _
  have charMap_top (i : Fin G.m) :
      charMap n ⟨Quot.mk R (i, Finset.univ), Finset.card_fin _⟩ = G.ι i := by
    ext t
    refine (charMap_mk (i, Finset.univ) (Finset.card_fin _) t).trans ?_
    have hid := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin (n + 1))))
      (Finset.card_fin _) (f := id) (fun _ ↦ Finset.mem_univ _) strictMono_id
    change G.ι i (stdSimplex.map _ t) = G.ι i t
    rw [← hid, stdSimplex.map_id_apply]
  { simplex k := {c : Quot R // card c = k + 1}
    charMap := charMap
    injOn_charMap k c t ht s hs h := by
      have h' := congrArg (fun x ↦ (inv x).2) h
      simp only [inv_charMap c ht, inv_charMap c hs] at h'
      exact eq_of_prof ht hs h'
    existsUnique_mem x := by
      obtain ⟨⟨i, y⟩, rfl⟩ := Quot.exists_rep x
      have hpos : 0 < (supp _ y).card := by
        refine Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h ↦ ?_)
        refine (one_ne_zero : (1 : ℝ) ≠ 0) ?_
        rw [← stdSimplex.sum_eq_one y]
        refine Finset.sum_eq_zero fun v _ ↦ le_antisymm (not_lt.1 fun hv ↦ ?_)
          (stdSimplex.zero_le y v)
        have hv' : v ∈ supp _ y := Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩
        rw [h] at hv'
        exact Finset.notMem_empty v hv'
      obtain ⟨k, hk⟩ : ∃ k, (supp _ y).card = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      obtain ⟨t, ht, hty⟩ := exists_map y hk
      refine ⟨⟨k, ⟨Quot.mk R (i, supp _ y), hk⟩⟩, ⟨t, ht, ?_⟩, ?_⟩
      · exact (charMap_mk (i, supp _ y) hk t).trans (congrArg (G.ι i) hty)
      · rintro ⟨k', c'⟩ ⟨s, hs, hxs⟩
        have h₁ : c'.1 = Quot.mk R (i, supp _ y) := by
          have := congrArg (fun x ↦ (inv x).1) hxs
          simp only [inv_charMap c' hs] at this
          exact this
        have hkk : k' = k := by
          have := c'.2
          rw [h₁] at this
          change (supp _ y).card = k' + 1 at this
          omega
        subst hkk
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext h₁))
    face_eq k c j := by
      set p := c.1.out
      have hp : p.2.card = k + 2 := card_out c
      let e := (Fin.succAboveOrderEmb j).trans (p.2.orderEmbOfFin hp)
      have hS : (Finset.univ.map e.toEmbedding).card = k + 1 := by
        rw [Finset.card_map, Finset.card_fin]
      refine ⟨⟨Quot.mk R (p.1, Finset.univ.map e.toEmbedding), hS⟩, fun t ↦ ?_⟩
      refine Eq.trans ?_ (charMap_mk (p.1, Finset.univ.map e.toEmbedding) hS t).symm
      have he : Finset.orderEmbOfFin _ hS = e :=
        (Finset.orderEmbOfFin_unique' hS fun x ↦ Finset.mem_map_of_mem _ (Finset.mem_univ x)).symm
      change G.ι p.1 (stdSimplex.map _ (stdSimplex.map _ t)) = G.ι p.1 (stdSimplex.map _ t)
      rw [he, stdSimplex.map_comp_apply]
      rfl
    isOpen_iff A := by
      refine ⟨fun h k c ↦ h.preimage (charMap k c).continuous, fun h ↦ ?_⟩
      refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun i ↦ ?_)
      have := h n ⟨Quot.mk R (i, Finset.univ), Finset.card_fin _⟩
      rwa [charMap_top] at this }

end SingularChainGluing

end TopCat
