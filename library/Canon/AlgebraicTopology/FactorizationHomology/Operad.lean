import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.AlgebraicTopology.FactorizationHomology.Disk
import Mathlib.AlgebraicTopology.SingularSet

open CategoryTheory Topology TopologicalSpace
open scoped NNReal

noncomputable section

universe u

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X]

def coloredOperad {C : Type u} (c : C → Opens X) : ColoredOperad.{u, 0} where
  Color := C
  Mul _ _ U V := PLift (Pairwise (fun i j => Disjoint (c (U i)) (c (U j))) ∧ ∀ i, c (U i) ≤ c V)
  str :=
    { relabel := fun e φ => ⟨⟨fun _ _ h => φ.down.1 (e.injective.ne h), fun i => φ.down.2 (e i)⟩⟩
      id := fun _ => ⟨⟨fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => le_rfl⟩⟩
      comp := fun φ ω => ⟨⟨by
        rintro ⟨j, i⟩ ⟨j', i'⟩ h
        by_cases hj : j = j'
        · subst hj
          exact (φ j).down.1 fun hi => h (Sigma.ext rfl (heq_of_eq hi))
        · exact (ω.down.1 hj).mono ((φ j).down.2 i) ((φ j').down.2 i'),
        fun p => ((φ p.1).down.2 p.2).trans (ω.down.2 p.1)⟩⟩
      relabel_refl := fun _ => rfl
      relabel_trans := fun _ _ _ => rfl
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      comp_assoc := fun _ _ _ => rfl
      comp_relabel_outer := fun _ _ _ => rfl
      comp_relabel_inner := fun _ _ _ => rfl }

abbrev operad (X : Type*) [TopologicalSpace X] : ColoredOperad := coloredOperad (id : Opens X → _)

end TopologicalSpace.Opens

namespace TopMfld

variable {n : ℕ}

abbrev diskPosetOperad (M : TopMfld n) : ColoredOperad :=
  Opens.coloredOperad (Subtype.val : {U : Opens M // Nonempty (U ≃ₜ 𝔼 n)} → Opens M)

end TopMfld

namespace TopologicalSpace

def MoorePath (E : Type*) [TopologicalSpace E] : Type _ :=
  {p : ℝ≥0 × C(ℝ≥0, E) // ∀ t, p.1 ≤ t → p.2 t = p.2 p.1}

instance instTopologicalSpaceMoorePath (E : Type*) [TopologicalSpace E] :
    TopologicalSpace (MoorePath E) := by
  unfold MoorePath; infer_instance

namespace MoorePath

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']

def const (x : E) : MoorePath E := ⟨(0, ContinuousMap.const _ x), fun _ _ => rfl⟩

def map (F : C(E, E')) (γ : MoorePath E) : MoorePath E' :=
  ⟨(γ.1.1, F.comp γ.1.2), fun t ht => congrArg F (γ.2 t ht)⟩

def trans (γ δ : MoorePath E) (h : γ.1.2 γ.1.1 = δ.1.2 0) : MoorePath E :=
  ⟨(γ.1.1 + δ.1.1, ⟨fun t => if t ≤ γ.1.1 then γ.1.2 t else δ.1.2 (t - γ.1.1),
    Continuous.if_le γ.1.2.continuous (δ.1.2.continuous.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun t ht => by rw [ht, tsub_self, h]⟩), by
    intro t ht
    simp only [ContinuousMap.coe_mk]
    split_ifs with h₁ h₂ h₂
    · rw [γ.2 t (le_self_add.trans ht), γ.2 _ le_self_add]
    · exact (h₂ (ht.trans h₁)).elim
    · have h₀ : δ.1.1 = 0 := nonpos_iff_eq_zero.1 ((add_le_iff_nonpos_right _).1 h₂)
      rw [δ.2 _ (le_tsub_of_add_le_left ht), h₀, ← h, γ.2 _ le_self_add]
    · rw [add_tsub_cancel_left, δ.2 _ (le_tsub_of_add_le_left ht)]⟩

end MoorePath

variable {k : ℕ} {X : Type u} [TopologicalSpace X]

def DiskEmbMul (k : ℕ) (X : Type u) [TopologicalSpace X] {I : Type} [Finite I]
    (e : I → {f : C(𝔼 k, X) // IsOpenEmbedding f}) (f : {f : C(𝔼 k, X) // IsOpenEmbedding f}) :
    Type u :=
  {p : (I → (TopMfld.euclidean k ⟶ TopMfld.euclidean k)) ×
      (I → MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f}) //
    Pairwise (fun i j => Disjoint (Set.range (p.1 i)) (Set.range (p.1 j))) ∧
      ∀ i, (p.2 i).1.2 0 = ⟨f.1.comp (p.1 i).1, f.2.comp (p.1 i).2⟩ ∧
        (p.2 i).1.2 (p.2 i).1.1 = e i}

instance instTopologicalSpaceDiskEmbMul (k : ℕ) (X : Type u) [TopologicalSpace X] {I : Type}
    [Finite I] (e : I → {f : C(𝔼 k, X) // IsOpenEmbedding f})
    (f : {f : C(𝔼 k, X) // IsOpenEmbedding f}) : TopologicalSpace (DiskEmbMul k X e f) := by
  unfold DiskEmbMul; infer_instance

namespace DiskEmbMul

def precomp (g : TopMfld.euclidean k ⟶ TopMfld.euclidean k) :
    C({f : C(𝔼 k, X) // IsOpenEmbedding f}, {f : C(𝔼 k, X) // IsOpenEmbedding f}) :=
  ⟨fun x => ⟨x.1.comp g.1, x.2.comp g.2⟩,
    ((ContinuousMap.continuous_precomp g.1).comp continuous_subtype_val).subtype_mk _⟩

def id (f : {f : C(𝔼 k, X) // IsOpenEmbedding f}) : DiskEmbMul k X (fun _ : PUnit => f) f :=
  ⟨(fun _ => 𝟙 _, fun _ => MoorePath.const f),
    fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => ⟨rfl, rfl⟩⟩

def relabel {I I' : Type} [Finite I] [Finite I'] {e : I' → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
    {f : {f : C(𝔼 k, X) // IsOpenEmbedding f}} (σ : I ≃ I') :
    C(DiskEmbMul k X e f, DiskEmbMul k X (e ∘ σ) f) where
  toFun x := ⟨(fun i => x.1.1 (σ i), fun i => x.1.2 (σ i)),
    fun _ _ h => x.2.1 (σ.injective.ne h), fun i => x.2.2 (σ i)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.prodMk
      (continuous_pi fun i => ((continuous_apply (σ i)).comp continuous_fst).comp
        continuous_subtype_val)
      (continuous_pi fun i => ((continuous_apply (σ i)).comp continuous_snd).comp
        continuous_subtype_val)

def comp {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
    {e : ∀ j, I j → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
    {f : J → {f : C(𝔼 k, X) // IsOpenEmbedding f}} {f' : {f : C(𝔼 k, X) // IsOpenEmbedding f}} :
    C((∀ j, DiskEmbMul k X (e j) (f j)) × DiskEmbMul k X f f',
      DiskEmbMul k X (fun p : Σ j, I j => e p.1 p.2) f') where
  toFun x :=
    have hs (γ δ : MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f}) (h : γ.1.2 γ.1.1 = δ.1.2 0) :
        (γ.trans δ h).1.2 0 = γ.1.2 0 :=
      if_pos zero_le
    have ht (γ δ : MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f}) (h : γ.1.2 γ.1.1 = δ.1.2 0) :
        (γ.trans δ h).1.2 (γ.trans δ h).1.1 = δ.1.2 δ.1.1 := by
      change (if γ.1.1 + δ.1.1 ≤ γ.1.1 then γ.1.2 (γ.1.1 + δ.1.1)
        else δ.1.2 (γ.1.1 + δ.1.1 - γ.1.1)) = _
      split_ifs with h₂
      · have h₀ : δ.1.1 = 0 := nonpos_iff_eq_zero.1 ((add_le_iff_nonpos_right _).1 h₂)
        rw [γ.2 _ le_self_add, h, h₀]
      · rw [add_tsub_cancel_left]
    have h (p : Σ j, I j) : ((x.2.1.2 p.1).map (precomp ((x.1 p.1).1.1 p.2))).1.2
        ((x.2.1.2 p.1).map (precomp ((x.1 p.1).1.1 p.2))).1.1 = ((x.1 p.1).1.2 p.2).1.2 0 :=
      (congrArg (precomp _) (x.2.2.2 p.1).2).trans ((x.1 p.1).2.2 p.2).1.symm
    ⟨(fun p => (x.1 p.1).1.1 p.2 ≫ x.2.1.1 p.1,
      fun p => ((x.2.1.2 p.1).map (precomp ((x.1 p.1).1.1 p.2))).trans ((x.1 p.1).1.2 p.2)
        (h p)), by
      rintro ⟨j, i⟩ ⟨j', i'⟩ h
      have hr (a b : TopMfld.euclidean k ⟶ TopMfld.euclidean k) :
          Set.range ⇑(a ≫ b) = ⇑b '' Set.range ⇑a := Set.range_comp ⇑b ⇑a
      rw [hr, hr]
      by_cases hj : j = j'
      · subst hj
        exact (Set.disjoint_image_iff (x.2.1.1 j).2.injective).2
          ((x.1 j).2.1 fun hi => h (Sigma.ext rfl (heq_of_eq hi)))
      · exact (x.2.2.1 hj).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _),
      fun p => ⟨(hs _ _ (h p)).trans
        (congrArg (precomp ((x.1 p.1).1.1 p.2)) (x.2.2.2 p.1).1),
        (ht _ _ (h p)).trans ((x.1 p.1).2.2 p.2).2⟩⟩
  continuous_toFun := by
    have htrans {Z : Type u} [TopologicalSpace Z]
        {A B : Z → MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f}} (hA : Continuous A)
        (hB : Continuous B) (h : ∀ z, (A z).1.2 (A z).1.1 = (B z).1.2 0) :
        Continuous fun z => (A z).trans (B z) (h z) := by
      have hA₁ : Continuous fun z => (A z).1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp hA)
      have hA₂ : Continuous fun z => (A z).1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp hA)
      have hB₁ : Continuous fun z => (B z).1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp hB)
      have hB₂ : Continuous fun z => (B z).1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp hB)
      let G : C(Z × ℝ≥0, {f : C(𝔼 k, X) // IsOpenEmbedding f}) :=
        ⟨fun q => if q.2 ≤ (A q.1).1.1 then (A q.1).1.2 q.2 else (B q.1).1.2 (q.2 - (A q.1).1.1),
          Continuous.if_le ((hA₂.comp continuous_fst).eval continuous_snd)
            ((hB₂.comp continuous_fst).eval (continuous_snd.sub (hA₁.comp continuous_fst)))
            continuous_snd (hA₁.comp continuous_fst) fun q hq => by
              rw [hq, tsub_self, h]⟩
      exact ((hA₁.add hB₁).prodMk G.curry.continuous).subtype_mk _
    have hmap {Z : Type u} [TopologicalSpace Z]
        {A : Z → MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        {F : Z → C({f : C(𝔼 k, X) // IsOpenEmbedding f}, {f : C(𝔼 k, X) // IsOpenEmbedding f})}
        (hA : Continuous A) (hF : Continuous fun q : Z × {f : C(𝔼 k, X) // IsOpenEmbedding f} =>
          F q.1 q.2) :
        Continuous fun z => (A z).map (F z) := by
      have hA₁ : Continuous fun z => (A z).1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp hA)
      have hA₂ : Continuous fun z => (A z).1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp hA)
      let G : C(Z × ℝ≥0, {f : C(𝔼 k, X) // IsOpenEmbedding f}) :=
        ⟨fun q => F q.1 ((A q.1).1.2 q.2),
          hF.comp (continuous_fst.prodMk ((hA₂.comp continuous_fst).eval continuous_snd))⟩
      exact (hA₁.prodMk G.curry.continuous).subtype_mk _
    have hg (p : Σ j, I j) : Continuous fun x : (∀ j, DiskEmbMul k X (e j) (f j)) ×
        DiskEmbMul k X f f' => ((x.1 p.1).1.1 p.2).1 :=
      continuous_subtype_val.comp ((continuous_apply p.2).comp (continuous_fst.comp
        (continuous_subtype_val.comp ((continuous_apply p.1).comp continuous_fst))))
    apply Continuous.subtype_mk
    exact Continuous.prodMk
      (continuous_pi fun p : Σ j, I j => ((ContinuousMap.continuous_comp' (X := 𝔼 k)).comp
        (Continuous.prodMk (hg p)
          (continuous_subtype_val.comp ((continuous_apply p.1).comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)
      (continuous_pi fun p => htrans (hmap
        ((continuous_apply p.1).comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd)))
        (((ContinuousMap.continuous_comp' (X := 𝔼 k)).comp (Continuous.prodMk
          ((hg p).comp continuous_fst) (continuous_subtype_val.comp continuous_snd))).subtype_mk
          _))
        ((continuous_apply p.2).comp (continuous_snd.comp (continuous_subtype_val.comp
          ((continuous_apply p.1).comp continuous_fst)))) _)

def operadStructure (k : ℕ) (X : Type u) [TopologicalSpace X] :
    ColoredOperad.Structure {f : C(𝔼 k, X) // IsOpenEmbedding f}
      fun (I : Type) [Finite I] e f => DiskEmbMul k X e f where
  relabel σ x := DiskEmbMul.relabel σ x
  id := DiskEmbMul.id
  comp φ ω := DiskEmbMul.comp (φ, ω)
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  id_comp ω := by
    have h (γ : MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f}) (x)
        (h : γ.1.2 γ.1.1 = (MoorePath.const x).1.2 0) : γ.trans (MoorePath.const x) h = γ := by
      refine Subtype.ext (Prod.ext (add_zero _) (ContinuousMap.ext fun t => ?_))
      change (if t ≤ γ.1.1 then _ else x) = _
      split_ifs with ht
      · rfl
      · exact h.symm.trans (γ.2 t (le_of_not_ge ht)).symm
    refine Subtype.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · rfl
    · exact h _ _ (ω.2.2 p.1).2
  comp_id φ := by
    have h (x) (δ : MoorePath {f : C(𝔼 k, X) // IsOpenEmbedding f})
        (h : (MoorePath.const x).1.2 (MoorePath.const x).1.1 = δ.1.2 0) :
        (MoorePath.const x).trans δ h = δ := by
      refine Subtype.ext (Prod.ext (zero_add _) (ContinuousMap.ext fun t => ?_))
      change (if t ≤ 0 then x else δ.1.2 (t - 0)) = _
      split_ifs with ht
      · rw [nonpos_iff_eq_zero.1 ht]; exact h
      · rw [tsub_zero]
    refine Subtype.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · rfl
    · exact h _ _ (φ.2.2 p.2).1.symm
  comp_assoc φ χ ω := by
    have hlen {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
        {e : ∀ j, I j → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        {f : J → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        {f' : {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        (x : (∀ j, DiskEmbMul k X (e j) (f j)) × DiskEmbMul k X f f') (p : Σ j, I j) :
        ((comp x).1.2 p).1.1 = (x.2.1.2 p.1).1.1 + ((x.1 p.1).1.2 p.2).1.1 :=
      rfl
    have hpath {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
        {e : ∀ j, I j → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        {f : J → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        {f' : {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        (x : (∀ j, DiskEmbMul k X (e j) (f j)) × DiskEmbMul k X f f') (p : Σ j, I j) (t : ℝ≥0) :
        ((comp x).1.2 p).1.2 t = if t ≤ (x.2.1.2 p.1).1.1
          then precomp ((x.1 p.1).1.1 p.2) ((x.2.1.2 p.1).1.2 t)
          else ((x.1 p.1).1.2 p.2).1.2 (t - (x.2.1.2 p.1).1.1) :=
      rfl
    have hrel {I I' : Type} [Finite I] [Finite I']
        {e : I' → {f : C(𝔼 k, X) // IsOpenEmbedding f}}
        {f : {f : C(𝔼 k, X) // IsOpenEmbedding f}} (σ : I ≃ I') (x : DiskEmbMul k X e f)
        (i : I) : (relabel σ x).1.2 i = x.1.2 (σ i) :=
      rfl
    refine Subtype.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · rfl
    · obtain ⟨k, j, i⟩ := p
      refine Subtype.ext (Prod.ext (add_assoc _ _ _).symm (ContinuousMap.ext fun t => ?_))
      rw [hrel]
      simp only [hpath, hlen, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk,
        apply_ite (precomp _), tsub_le_iff_left, tsub_tsub]
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans le_self_add) h₂
  comp_relabel_outer _ _ _ := by
    refine Subtype.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · rfl
    · rfl
  comp_relabel_inner _ _ _ := by
    refine Subtype.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · rfl
    · rfl

end DiskEmbMul

def diskEmbOperad (k : ℕ) (X : Type u) [TopologicalSpace X] : SimplicialColoredOperad.{u, u} where
  Color := {f : C(𝔼 k, X) // IsOpenEmbedding f}
  Mul I _ e f := TopCat.toSSet.obj (TopCat.of (DiskEmbMul k X e f))
  level n :=
    { relabel σ x := (TopCat.toSSetObjEquiv _ n).symm
        ((DiskEmbMul.relabel σ).comp (TopCat.toSSetObjEquiv _ n x))
      id f := (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (DiskEmbMul.id f))
      comp φ ω := (TopCat.toSSetObjEquiv _ n).symm (DiskEmbMul.comp.comp
        ⟨fun s => (fun j => TopCat.toSSetObjEquiv _ n (φ j) s, TopCat.toSSetObjEquiv _ n ω s),
          (continuous_pi fun j => (TopCat.toSSetObjEquiv _ n (φ j)).continuous).prodMk
            (TopCat.toSSetObjEquiv _ n ω).continuous⟩)
      relabel_refl φ := (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun s =>
        (DiskEmbMul.operadStructure k X).relabel_refl _)
      relabel_trans e f φ := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, Equiv.apply_symm_apply]
        exact (DiskEmbMul.operadStructure k X).relabel_trans _ _ _)
      id_comp ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply,
          ContinuousMap.const_apply]
        exact (DiskEmbMul.operadStructure k X).id_comp _)
      comp_id φ := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply,
          ContinuousMap.const_apply]
        exact (DiskEmbMul.operadStructure k X).comp_id _)
      comp_assoc φ χ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        exact (DiskEmbMul.operadStructure k X).comp_assoc (fun k j => _) (fun k => _) _)
      comp_relabel_outer e φ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        exact (DiskEmbMul.operadStructure k X).comp_relabel_outer e
          (fun j => TopCat.toSSetObjEquiv _ n (φ j) s) (TopCat.toSSetObjEquiv _ n ω s))
      comp_relabel_inner e φ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        exact (DiskEmbMul.operadStructure k X).comp_relabel_inner e _ _) }
  map_relabel _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

end TopologicalSpace

namespace TopMfld

variable {n : ℕ}

abbrev DiskEmbMul (M : TopMfld n) {I : Type} [Finite I] (e : I → (euclidean n ⟶ M))
    (f : euclidean n ⟶ M) : Type :=
  TopologicalSpace.DiskEmbMul n M e f

abbrev diskEmbOperad (M : TopMfld n) : SimplicialColoredOperad.{0, 0} :=
  TopologicalSpace.diskEmbOperad n M

end TopMfld
