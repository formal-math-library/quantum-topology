import Canon.Braid.Perm
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Category
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Semantics
import Canon.RepresentationTheory.Deligne.Classical

/-!
# The symmetric group acts on tensor powers by permutation diagrams

In a category in which the morphisms between the tensor powers of an object `V` are the linear
combinations of perfect matchings, the symmetry of two copies of `V` being `ε` times the crossing,
the braid group acts on a tensor power of `V` through the permutation diagrams of its permutations;
an odd permutation carries the sign `ε`.
-/

universe w u

open CategoryTheory MonoidalCategory Equiv PartitionDiagram

namespace ComplementaryLemmas.BraidAction

variable {n : ℕ}

/-- A colouring is constant on the strands of a permutation diagram exactly when every input has the
colour of its output. -/
theorem colours_ofPerm {X : Type*} {σ : Perm (Fin n)} {x y : Fin n → X} :
    (ofPerm σ).Colours x y ↔ x = y ∘ σ := by
  constructor
  · intro h
    funext i
    exact h (Sum.inl i) (Sum.inr (σ i)) rfl
  · rintro rfl a b hab
    have (u : Fin n ⊕ Fin n) : Sum.elim (y ∘ σ) y u = y (Sum.elim σ id u) := by
      rcases u with u | u <;> rfl
    rw [this, this]
    exact congrArg y hab

/-- Permutation diagrams compose as permutations. -/
theorem ofPerm_comp_ofPerm (σ τ : Perm (Fin n)) :
    (ofPerm σ).comp (ofPerm τ) = ofPerm (τ * σ) := by
  refine ext_colours (X := Bool) fun x y => ?_
  rw [colours_comp, colours_ofPerm]
  constructor
  · rintro ⟨z, hz, hz'⟩
    rw [colours_ofPerm.1 hz, colours_ofPerm.1 hz']
    rfl
  · rintro rfl
    exact ⟨y ∘ τ, colours_ofPerm.2 rfl, colours_ofPerm.2 rfl⟩

/-- There is no closed loop in a composite of permutation diagrams. -/
theorem ofPerm_loops_ofPerm (σ τ : Perm (Fin n)) : (ofPerm σ).loops (ofPerm τ) = 0 :=
  loops_eq_zero_of_forall fun _ _ h => colours_ofPerm.1 h

/-- A permutation diagram is a perfect matching. -/
theorem isBrauer_ofPerm (σ : Perm (Fin n)) : (ofPerm σ).IsBrauer := by
  rintro (x | x)
  · refine ⟨Sum.inr (σ x), by simp, rfl, ?_⟩
    rintro (z | z) hz
    · exact Or.inl (congrArg _ (σ.injective hz).symm)
    · exact Or.inr (congrArg _ hz.symm)
  · refine ⟨Sum.inl (σ.symm x), by simp, (σ.apply_symm_apply x).symm, ?_⟩
    rintro (z | z) hz
    · exact Or.inr (congrArg _ (σ.eq_symm_apply.2 hz.symm))
    · exact Or.inl (congrArg _ hz.symm)

section Diagram

variable {k : Type u} [CommRing k] {t : k}

/-- The morphism of an admissible diagram is the diagram with coefficient one. -/
theorem mapDomain_ofDiagram {ι : Type} {size : ι → ℕ}
    {P : ∀ X Y : ι, PartitionDiagram (size X) (size Y) → Prop} {X Y : DiagramCategory k t size P}
    {p : PartitionDiagram (size X.as) (size Y.as)} (hp : P X.as Y.as p) :
    Finsupp.mapDomain Subtype.val (DiagramCategory.ofDiagram p : X ⟶ Y) = Finsupp.single p 1 := by
  have h : (DiagramCategory.ofDiagram p : X ⟶ Y) = Finsupp.single (⟨p, hp⟩ : {p // P X.as Y.as p})
      (1 : k) := by
    classical
    refine Finsupp.ext fun q => ?_
    rw [DiagramCategory.ofDiagram, Finsupp.subtypeDomain_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [Subtype.ext_iff]
  rw [h, Finsupp.mapDomain_single]

/-- An operation on diagrams takes the morphism of an admissible diagram to that of its image. -/
theorem relabel_ofDiagram {ι : Type} {size : ι → ℕ}
    {P : ∀ X Y : ι, PartitionDiagram (size X) (size Y) → Prop}
    {X Y X' Y' : DiagramCategory k t size P} {p : PartitionDiagram (size X.as) (size Y.as)}
    (hp : P X.as Y.as p) (φ : PartitionDiagram (size X.as) (size Y.as) →
      PartitionDiagram (size X'.as) (size Y'.as)) :
    (DiagramCategory.relabel φ (DiagramCategory.ofDiagram p : X ⟶ Y) : X' ⟶ Y') =
      DiagramCategory.ofDiagram (φ p) := by
  rw [DiagramCategory.relabel, mapDomain_ofDiagram hp, Finsupp.mapDomain_single]
  rfl

/-- The morphisms of admissible diagrams compose by stacking, with a factor `t` for every closed
loop. -/
theorem ofDiagram_comp {ι : Type} {size : ι → ℕ}
    {P : ∀ X Y : ι, PartitionDiagram (size X) (size Y) → Prop} {X Y Z : DiagramCategory k t size P}
    {p : PartitionDiagram (size X.as) (size Y.as)} (hp : P X.as Y.as p)
    {q : PartitionDiagram (size Y.as) (size Z.as)} (hq : P Y.as Z.as q) :
    (DiagramCategory.ofDiagram p : X ⟶ Y) ≫ (DiagramCategory.ofDiagram q : Y ⟶ Z) =
      (Finsupp.single (p.comp q) (t ^ p.loops q)).subtypeDomain _ := by
  change (linComp (fun p q => t ^ p.loops q)
    (Finsupp.mapDomain Subtype.val (DiagramCategory.ofDiagram p : X ⟶ Y))
    (Finsupp.mapDomain Subtype.val (DiagramCategory.ofDiagram q : Y ⟶ Z))).subtypeDomain _ = _
  rw [mapDomain_ofDiagram hp, mapDomain_ofDiagram hq, linComp_single_single, mul_one, mul_one]

/-- The morphisms of permutation diagrams compose as permutations. -/
theorem ofDiagram_ofPerm_comp (σ τ : Perm (Fin n)) :
    (DiagramCategory.ofDiagram (ofPerm σ) : (⟨n⟩ : BrauerCategory k t) ⟶ ⟨n⟩) ≫
      (DiagramCategory.ofDiagram (ofPerm τ) : (⟨n⟩ : BrauerCategory k t) ⟶ ⟨n⟩) =
        DiagramCategory.ofDiagram (ofPerm (τ * σ)) := by
  refine (ofDiagram_comp (isBrauer_ofPerm σ) (isBrauer_ofPerm τ)).trans ?_
  rw [ofPerm_comp_ofPerm, ofPerm_loops_ofPerm, pow_zero]
  rfl

end Diagram

/-- A strand on the left of a permutation diagram. -/
theorem whiskerLeft_ofPerm {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))} (h₀ : τ 0 = 0)
    (h : ∀ i : Fin n, τ i.succ = (σ i).succ) : (ofPerm σ).whiskerLeft = ofPerm τ := by
  refine ext_colours (X := Bool) fun x y => ?_
  rw [colours_whiskerLeft, colours_ofPerm, colours_ofPerm, funext_iff, funext_iff,
    Fin.forall_fin_succ]
  simp only [Function.comp_apply, h₀, h]

/-- A strand on the right of a permutation diagram. -/
theorem whiskerRight_ofPerm {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))}
    (h₀ : τ (Fin.last n) = Fin.last n) (h : ∀ i : Fin n, τ i.castSucc = (σ i).castSucc) :
    (ofPerm σ).whiskerRight = ofPerm τ := by
  refine ext_colours (X := Bool) fun x y => ?_
  rw [colours_whiskerRight, colours_ofPerm, colours_ofPerm, funext_iff, funext_iff,
    Fin.forall_fin_succ']
  simp only [Function.comp_apply, h₀, h, and_comm]

/-- The crossing is the diagram of the exchange of two letters. -/
theorem swap_eq_ofPerm : PartitionDiagram.swap = ofPerm (Equiv.swap (0 : Fin 2) 1) := by
  refine ext_colours (X := Bool) fun x y => ?_
  rw [colours_swap, colours_ofPerm, funext_iff, Fin.forall_fin_two]
  simp

section Braiding

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] (V : D)

/-- The braiding of the first two factors of `V ⊗ (V ⊗ 𝟙)`. -/
theorem braidFirst_unit : (BraidRep.braidFirst V (𝟙_ D)).hom =
    V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv := by
  rw [BraidRep.braidFirst_hom]
  monoidal

/-- The braiding of the first two factors, with one more factor on the right. -/
theorem braidFirst_whiskerRight {T T' : D} (e : T ⊗ V ≅ T') :
    (α_ V (V ⊗ T) V ≪≫ whiskerLeftIso V (α_ V T V ≪≫ whiskerLeftIso V e)).inv ≫
        (BraidRep.braidFirst V T).hom ▷ V ≫
          (α_ V (V ⊗ T) V ≪≫ whiskerLeftIso V (α_ V T V ≪≫ whiskerLeftIso V e)).hom =
      (BraidRep.braidFirst V T').hom := by
  rw [Iso.inv_comp_eq]
  have h := BraidRep.braidFirst_naturality V e.hom
  simp only [Iso.trans_hom, whiskerLeftIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← h, BraidRep.braidFirst_hom, BraidRep.braidFirst_hom]
  monoidal

/-- The braiding of the first two factors, with the last factor replaced by an equal object. -/
theorem eqToHom_comp_braidFirst {T T' : D} (h : T = T') :
    eqToHom (congrArg (V ⊗ V ⊗ ·) h) ≫ (BraidRep.braidFirst V T').hom ≫
      eqToHom (congrArg (V ⊗ V ⊗ ·) h).symm = (BraidRep.braidFirst V T).hom := by
  subst h
  simp

end Braiding

/-- An endomorphism tensored from the left, with the object replaced by an equal one. -/
theorem eqToHom_comp_whiskerLeft {D : Type*} [Category* D] [MonoidalCategory D] (V : D) {T T' : D}
    (h : T = T') (g : T' ⟶ T') :
    eqToHom (congrArg (V ⊗ ·) h) ≫ V ◁ g ≫ eqToHom (congrArg (V ⊗ ·) h).symm =
      V ◁ (eqToHom h ≫ g ≫ eqToHom h.symm) := by
  subst h
  simp

/-- The two constructions of the tensor powers of an object agree. -/
theorem tensorPow_eq {D : Type*} [Category* D] [MonoidalCategory D] (V : D) :
    ∀ n : ℕ, tensorPow V n = BraidRep.tensorPow V n
  | 0 => rfl
  | n + 1 => congrArg (V ⊗ ·) (tensorPow_eq V n)

section Action

variable {k : Type w} [Field k] {δ ε : k} (R : DeligneCategory.OfBrauer.{w, u} k δ ε)

/-- The endomorphism of a tensor power of the generating object that belongs to the diagram of a
permutation. -/
noncomputable def permHom (σ : Perm (Fin n)) : tensorPow R.V n ⟶ tensorPow R.V n :=
  R.hom ⟨n⟩ ⟨n⟩ (DiagramCategory.ofDiagram (ofPerm σ))

/-- The identity permutation acts as the identity. -/
theorem permHom_one : permHom R (1 : Perm (Fin n)) = 𝟙 _ := R.hom_id ⟨n⟩

/-- The actions of two permutations compose to that of their product. -/
theorem permHom_comp_permHom (σ τ : Perm (Fin n)) :
    permHom R σ ≫ permHom R τ = permHom R (τ * σ) :=
  (R.hom_comp _ _).trans (congrArg _ (ofDiagram_ofPerm_comp σ τ))

/-- A further factor on the left, which the permutation fixes. -/
theorem whiskerLeft_permHom {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))} (h₀ : τ 0 = 0)
    (h : ∀ i : Fin n, τ i.succ = (σ i).succ) : R.V ◁ permHom R σ = permHom R τ := by
  refine (R.whiskerLeft_hom _).trans (congrArg _ ?_)
  rw [← whiskerLeft_ofPerm h₀ h]
  exact relabel_ofDiagram (isBrauer_ofPerm σ) _

/-- A further factor on the right, which the permutation fixes. -/
theorem permHom_whiskerRight {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))}
    (h₀ : τ (Fin.last n) = Fin.last n) (h : ∀ i : Fin n, τ i.castSucc = (σ i).castSucc) :
    (tensorPowSuccIso R.V n).inv ≫ permHom R σ ▷ R.V ≫ (tensorPowSuccIso R.V n).hom =
      permHom R τ := by
  refine (R.whiskerRight_hom _).trans (congrArg _ ?_)
  rw [← whiskerRight_ofPerm h₀ h]
  exact relabel_ofDiagram (isBrauer_ofPerm σ) _

/-- The symmetry of the first two factors of a tensor power. -/
noncomputable def firstBraiding (m : ℕ) : tensorPow R.V (m + 2) ⟶ tensorPow R.V (m + 2) :=
  (BraidRep.braidFirst R.V (tensorPow R.V m)).hom

/-- The symmetry of the first two factors of a tensor power is `ε` times the crossing of the first
two strands. -/
theorem firstBraiding_eq (m : ℕ) :
    firstBraiding R m = ε • permHom R (Equiv.swap (0 : Fin (m + 2)) 1) := by
  induction m with
  | zero =>
    refine (braidFirst_unit R.V).trans (R.braiding_hom.trans ?_)
    rw [swap_eq_ofPerm]
    rfl
  | succ m ih =>
    refine (braidFirst_whiskerRight R.V (tensorPowSuccIso R.V m)).symm.trans ?_
    change (tensorPowSuccIso R.V (m + 2)).inv ≫ firstBraiding R m ▷ R.V ≫
      (tensorPowSuccIso R.V (m + 2)).hom = _
    rw [ih, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    refine congrArg (ε • ·) (permHom_whiskerRight R ?_ fun i => ?_)
    · exact swap_apply_of_ne_of_ne (Fin.last_pos.ne') (by simp [Fin.ext_iff])
    · exact (Fin.castSucc_injective _).swap_apply 0 1 i

/-- The sign `ε` is a square root of one: the symmetry of two copies of an object is its own
inverse. -/
theorem mul_self_eq_one (R : DeligneCategory.OfBrauer.{w, u} k δ ε) : ε * ε = 1 := by
  have h : firstBraiding R 0 ≫ firstBraiding R 0 = 𝟙 _ := BraidRep.braidFirst_hom_comp_self R.V _
  rw [firstBraiding_eq, Linear.smul_comp, Linear.comp_smul, permHom_comp_permHom, swap_mul_self,
    smul_smul] at h
  have h1 : (ε * ε) • 𝟙 (⟨2⟩ : BrauerCategory k δ) = 𝟙 _ :=
    (R.hom _ _).injective (((R.hom _ _).map_smul _ _).trans (h.trans (R.hom_id ⟨2⟩).symm))
  have h2 := congrArg (fun f : {p : PartitionDiagram 2 2 // p.IsBrauer} →₀ k =>
    f ⟨identity 2, isBrauer_ofPerm 1⟩) h1
  change ε * ε * Finsupp.single (identity 2) (1 : k) (identity 2) =
    Finsupp.single (identity 2) (1 : k) (identity 2) at h2
  rwa [Finsupp.single_eq_same, mul_one] at h2

/-- The generators of the braid group act on a tensor power by `ε` times the crossings. -/
theorem gen_eq : ∀ (n : ℕ) (i : Fin n),
    eqToHom (tensorPow_eq R.V (n + 1)) ≫ (BraidRep.gen R.V n i).hom ≫
      eqToHom (tensorPow_eq R.V (n + 1)).symm =
        ε • permHom R (Braid.BraidGroup.adjSwap (n + 1) i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      exact (eqToHom_comp_braidFirst R.V (tensorPow_eq R.V n)).trans (firstBraiding_eq R n)
    | succ j =>
      refine (eqToHom_comp_whiskerLeft R.V (tensorPow_eq R.V (n + 1)) _).trans ?_
      rw [gen_eq n j, MonoidalLinear.whiskerLeft_smul]
      refine congrArg (ε • ·) (whiskerLeft_permHom R ?_ fun i => ?_)
      · exact swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      · exact (Fin.succ_injective (n + 1)).swap_apply ⟨j, by omega⟩ ⟨j + 1, by omega⟩ i

/-- The symmetric group acts on a tensor power of the generating object by the permutation diagrams,
an odd permutation with the sign `ε`. -/
noncomputable def permEnd (n : ℕ) : Perm (Fin n) →* End (tensorPow R.V n) where
  toFun σ := (if Perm.sign σ = 1 then (1 : k) else ε) • permHom R σ
  map_one' := by rw [map_one, if_pos rfl, one_smul]; exact permHom_one R
  map_mul' σ τ := by
    rw [End.mul_def, Linear.smul_comp, Linear.comp_smul, permHom_comp_permHom, smul_smul, map_mul]
    congr 1
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;>
      rcases Int.units_eq_one_or (Perm.sign τ) with h' | h' <;> simp [h, h', mul_self_eq_one R]

/-- The braid group acts on a tensor power of the generating object by the diagrams of the
permutations, an odd permutation with the sign `ε`. -/
theorem rep_eq (b : Braid.BraidGroup n) :
    eqToHom (tensorPow_eq R.V n) ≫ (BraidRep.rep R.V n b).hom ≫
      eqToHom (tensorPow_eq R.V n).symm =
        (if Perm.sign (Braid.BraidGroup.toPerm n b) = 1 then (1 : k) else ε) •
          R.hom ⟨n⟩ ⟨n⟩ (DiagramCategory.ofDiagram (ofPerm (Braid.BraidGroup.toPerm n b))) := by
  have h : (eqToIso (tensorPow_eq R.V n).symm).conj.toMonoidHom.comp
      ((Aut.toEnd _).comp (BraidRep.rep R.V n)) =
        (permEnd R n).comp (Braid.BraidGroup.toPerm n) := by
    refine MonoidHom.eq_of_eqOn_dense (Braid.BraidGroup.closure_range_σ n) ?_
    rintro _ ⟨i, rfl⟩
    obtain _ | n := n
    · exact i.elim0
    · change eqToHom (tensorPow_eq R.V (n + 1)) ≫ (BraidRep.rep R.V (n + 1)
        (Braid.BraidGroup.σ (n := n + 1) i)).hom ≫ eqToHom (tensorPow_eq R.V (n + 1)).symm =
          permEnd R (n + 1) (Braid.BraidGroup.toPerm (n + 1) (Braid.BraidGroup.σ i))
      rw [BraidRep.rep_σ R.V n i, gen_eq, Braid.BraidGroup.toPerm_σ]
      have h : Perm.sign (Braid.BraidGroup.adjSwap (n + 1) i) ≠ 1 := by
        rw [Braid.BraidGroup.adjSwap, Perm.sign_swap (by simp [Fin.ext_iff])]
        decide
      exact (congrArg (· • permHom R (Braid.BraidGroup.adjSwap (n + 1) i)) (if_neg h)).symm
  exact DFunLike.congr_fun h b

end Action

end ComplementaryLemmas.BraidAction
