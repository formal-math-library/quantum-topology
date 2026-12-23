import Canon.AlgebraicTopology.Spectrum.Symmetric.Equivariant

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Simplicial

noncomputable section

namespace SSet.SymmetricSpectrum.EquivariantSanity

/-- For a trivial group, lifting against `G`-maps whose underlying map is in `T` is
lifting against `T` (every `G`-action is trivial, so every lift is equivariant). -/
theorem llp_inverseImage_forget_iff_of_subsingleton {V : Type*} [Category V] {G : Type*} [Monoid G]
    [Subsingleton G] (T : MorphismProperty V) {A B : Action V G} (f : A ⟶ B) :
    (T.inverseImage (Action.forget V G)).llp f ↔ T.llp f.hom := by
  have hρ (M : Action V G) (g : G) : M.ρ g = 𝟙 M.V := by rw [Subsingleton.elim g 1, M.ρ_one]
  constructor
  · intro h X Y p hp
    refine ⟨fun {u v} sq => ?_⟩
    let p' : Action.trivial G X ⟶ Action.trivial G Y :=
      ⟨p, fun _ => by
        change 𝟙 X ≫ p = p ≫ 𝟙 Y
        simp only [Category.id_comp, Category.comp_id]⟩
    let u' : A ⟶ Action.trivial G X := ⟨u, fun g => by
      change A.ρ g ≫ u = u ≫ 𝟙 X
      simp only [hρ, Category.id_comp, Category.comp_id]⟩
    let v' : B ⟶ Action.trivial G Y := ⟨v, fun g => by
      change B.ρ g ≫ v = v ≫ 𝟙 Y
      simp only [hρ, Category.id_comp, Category.comp_id]⟩
    have sq' : CommSq u' f p' v' := ⟨Action.Hom.ext sq.w⟩
    have := (h p' hp).sq_hasLift sq'
    exact ⟨⟨{ l := sq'.lift.hom
              fac_left := congrArg Action.Hom.hom sq'.fac_left
              fac_right := congrArg Action.Hom.hom sq'.fac_right }⟩⟩
  · intro h X Y p hp
    refine ⟨fun {u v} sq => ?_⟩
    have sq' : CommSq u.hom f.hom p.hom v.hom := ⟨congrArg Action.Hom.hom sq.w⟩
    have := (h p.hom hp).sq_hasLift sq'
    exact ⟨⟨{ l := ⟨sq'.lift, fun g => by simp only [hρ, Category.id_comp, Category.comp_id]⟩
              fac_left := Action.Hom.ext sq'.fac_left
              fac_right := Action.Hom.ext sq'.fac_right }⟩⟩

/-- For the trivial group, a flat `G`-cofibration is exactly a map whose underlying map is a flat
cofibration (an `S`-cofibration). -/
theorem flatGCofibrations_iff_of_subsingleton [toSymmetricSequence.{u}.IsRightAdjoint]
    (G : Type) [Group G] [Subsingleton G] {A B : Action SSet.SymmetricSpectrum.{u} G}
    (f : A ⟶ B) : flatGCofibrations G f ↔ sCofibrations f.hom := by
  have e : (sCofibrations.{u}).rlp.llp = sCofibrations := MorphismProperty.llp_rlp_llp _
  unfold flatGCofibrations
  rw [llp_inverseImage_forget_iff_of_subsingleton, e]

/-- For the trivial group, a projective `G`-cofibration is exactly a map whose underlying map is
a projective cofibration: it lifts against every level trivial fibration
(`levelTrivialFibrations`). -/
theorem projectiveGCofibrations_iff_of_subsingleton (G : Type) [Group G] [Subsingleton G]
    {A B : Action SSet.SymmetricSpectrum.{u} G} (f : A ⟶ B) :
    projectiveGCofibrations G f ↔ levelTrivialFibrations.llp f.hom := by
  unfold projectiveGCofibrations
  exact llp_inverseImage_forget_iff_of_subsingleton _ f

/-- The pointed simplicial set `(T × L)₊`, levelwise `Option (T × Lₖ)` with basepoint
`none`. -/
def plusProd (T : Type u) (L : SSet.{u}) : SSet.{u} where
  obj k := Option (T × L.obj k)
  map θ := ↾Option.map (Prod.map id (L.map θ))
  map_id k := by
    ext (_ | ⟨t, l⟩) : 3
    · rfl
    · change some (t, L.map (𝟙 k) l) = some (t, l)
      rw [Functor.map_id_apply]
  map_comp θ θ' := by
    ext (_ | ⟨t, l⟩) : 3
    · rfl
    · change some (t, L.map (θ ≫ θ') l) = some (t, L.map θ' (L.map θ l))
      rw [Functor.map_comp_apply]

/-- `(f × g)₊ : (T × L)₊ ⟶ (T' × L')₊`. -/
def plusMap {T T' : Type u} {L L' : SSet.{u}} (f : T → T') (g : L ⟶ L') :
    plusProd T L ⟶ plusProd T' L' where
  app k := ↾Option.map (Prod.map f (g.app k))
  naturality k k' θ := by
    ext (_ | ⟨t, l⟩) : 3
    · rfl
    · change some (f t, g.app k' (L.map θ l)) = some (f t, L'.map θ (g.app k l))
      rw [NatTrans.naturality_apply]

/-- The basepoint `none` of `(T × L)₊`. -/
def plusBase (T : Type u) (L : SSet.{u}) : 𝟙_ SSet.{u} ⟶ plusProd T L where
  app _ := ↾fun _ => none

/-- The based map `(T × L)₊ ⟶ Z` which is `w t` on the summand `t`. -/
def plusDesc {T : Type u} {L : SSet.{u}} (Z : PointedSSet.{u}) (w : T → (L ⟶ Z.right)) :
    plusProd T L ⟶ Z.right where
  app k := ↾fun x => match x with
    | none => Z.hom.app k PUnit.unit
    | some (t, l) => (w t).app k l
  naturality k k' θ := by
    ext (_ | ⟨t, l⟩) : 3
    · exact NatTrans.naturality_apply Z.hom θ PUnit.unit
    · exact NatTrans.naturality_apply (w t) θ l

/-- The free symmetric sequence `G_n(L₊)`, `m ↦ (Σ(n, m) × L)₊`. -/
def freeSeq (n : ℕ) (L : SSet.{u}) : SymmetricSequence PointedSSet.{u} where
  obj m := Under.mk (plusBase (ULift.{u} ((⟨n⟩ : PermutationCategory) ⟶ m)) L)
  map e := Under.homMk (plusMap (fun σ => ⟨σ.down ≫ e⟩) (𝟙 L)) rfl
  map_id m := by
    refine Under.UnderMorphism.ext ?_
    ext k (_ | ⟨⟨σ⟩, l⟩) : 4
    · rfl
    · change some ((⟨σ ≫ 𝟙 m⟩ : ULift _), l) = some ((⟨σ⟩ : ULift _), l)
      rw [Category.comp_id]
  map_comp e e' := by
    refine Under.UnderMorphism.ext ?_
    ext k (_ | ⟨⟨σ⟩, l⟩) : 4
    · rfl
    · change some ((⟨σ ≫ e ≫ e'⟩ : ULift _), l) = some ((⟨(σ ≫ e) ≫ e'⟩ : ULift _), l)
      rw [Category.assoc]

/-- `G_n(j₊)`. -/
def freeSeqMap (n : ℕ) {K L : SSet.{u}} (j : K ⟶ L) : freeSeq n K ⟶ freeSeq n L where
  app m := Under.homMk (plusMap id j) rfl
  naturality m m' e := by
    refine Under.UnderMorphism.ext ?_
    ext k (_ | ⟨⟨σ⟩, l⟩) : 4 <;> rfl

/-- The map `G_n(L₊) ⟶ R` adjoint to `v : L ⟶ Rₙ`. -/
def freeSeqDesc (n : ℕ) {L : SSet.{u}} (R : SymmetricSequence PointedSSet.{u})
    (v : L ⟶ (R.obj ⟨n⟩).right) : freeSeq n L ⟶ R where
  app m := Under.homMk (plusDesc (R.obj m) fun σ => v ≫ (R.map σ.down).right) rfl
  naturality m m' e := by
    refine Under.UnderMorphism.ext ?_
    ext k (_ | ⟨⟨σ⟩, l⟩) : 4
    · exact (congrArg (fun f => f.app k PUnit.unit) (Under.w (R.map e))).symm
    · change ((R.map (σ ≫ e)).right.app k (v.app k l)) =
        (R.map e).right.app k ((R.map σ).right.app k (v.app k l))
      rw [Functor.map_comp, Under.comp_right]
      rfl

/-- `G_n(j₊)` is a levelwise monomorphism when `j` is one. -/
theorem mono_freeSeqMap (n : ℕ) {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (m) :
    Mono ((freeSeqMap n j).app m).right := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  have hj : Function.Injective (j.app k) := by
    rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app j).1 inferInstance k
  rintro (_ | ⟨σ, x⟩) (_ | ⟨σ', x'⟩) h
  · rfl
  · cases h
  · cases h
  · change some (σ, j.app k x) = some (σ', j.app k x') at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, hj h.2]

/-- A map of symmetric sequences lifting against every levelwise monomorphism lifts, at
each level, against every monomorphism of simplicial sets. -/
theorem rlp_monomorphisms_app {Q R : SymmetricSequence PointedSSet.{u}} (q : Q ⟶ R)
    (hq : sequenceMonomorphisms.rlp q) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (q.app ⟨n⟩).right := by
  intro K L j hj
  refine ⟨fun {u v} sq => ?_⟩
  have := hq (freeSeqMap n j) (fun m => mono_freeSeqMap n j m)
  have sq' : CommSq (freeSeqDesc n Q u) (freeSeqMap n j) q (freeSeqDesc n R v) := ⟨by
    ext m : 2
    refine Under.UnderMorphism.ext ?_
    ext k (_ | ⟨⟨σ⟩, l⟩) : 4
    · exact congrArg (fun f => f.app k PUnit.unit) (Under.w (q.app m))
    · change (q.app m).right.app k ((Q.map σ).right.app k (u.app k l)) =
        (R.map σ).right.app k (v.app k (j.app k l))
      have h1 := congrArg (fun f : K ⟶ (R.obj ⟨n⟩).right => f.app k l) sq.w
      have h2 := congrArg (fun f : Q.obj ⟨n⟩ ⟶ R.obj m => f.right.app k (u.app k l))
        (q.naturality σ)
      dsimp only at h1 h2
      rw [Under.comp_right, Under.comp_right, NatTrans.comp_app, NatTrans.comp_app,
        types_comp_apply, types_comp_apply] at h2
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h1
      rw [h2, h1]⟩
  let ι : L ⟶ plusProd (ULift.{u} ((⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩)) L :=
    { app k := ↾fun l => some (⟨𝟙 _⟩, l) }
  refine ⟨⟨{ l := ι ≫ (sq'.lift.app ⟨n⟩).right, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext k x
    have h := congrArg (fun f : freeSeq n K ⟶ Q => (f.app ⟨n⟩).right.app k (some (⟨𝟙 _⟩, x)))
      sq'.fac_left
    have e : (Q.map (𝟙 (⟨n⟩ : PermutationCategory))).right.app k (u.app k x) = u.app k x := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact h.trans e
  · ext k x
    have h := congrArg (fun f : freeSeq n L ⟶ R => (f.app ⟨n⟩).right.app k (some (⟨𝟙 _⟩, x)))
      sq'.fac_right
    have e : (R.map (𝟙 (⟨n⟩ : PermutationCategory))).right.app k (v.app k x) = v.app k x := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact h.trans e

/-- The value at vertex `0` of a simplex of `Δ[1]`. -/
noncomputable def vert₀ {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) : Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom 0

/-- On simplices of `∂Δ[1]`, the value at vertex `0` is stable under faces and
degeneracies. -/
theorem vert₀_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (t : (∂Δ[1] : SSet.{u}).obj m) :
    vert₀ ((Δ[1] : SSet.{u}).map θ t.1) = vert₀ t.1 := by
  induction m using Opposite.rec with | op m =>
  induction m' using Opposite.rec with | op m' =>
  obtain ⟨d⟩ := m
  obtain ⟨d'⟩ := m'
  obtain ⟨t, ht⟩ := t
  rw [mem_boundary_iff_notMem_range] at ht
  obtain ⟨j, hj⟩ := ht
  change t (θ.unop.toOrderHom 0) = t 0
  have h1 : t (θ.unop.toOrderHom 0) ≠ j := fun h => hj ⟨_, h⟩
  have h2 : t 0 ≠ j := fun h => hj ⟨_, h⟩
  revert h1 h2
  generalize t (θ.unop.toOrderHom 0) = a
  generalize t 0 = b
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, Fin.zero_eta, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, not_true_eq_false, imp_false, imp_self, implies_true]

/-- The map `A ⊗ ∂Δ[1] ⟶ A` which is `q` at the end `0` and the identity at the end
`1`. -/
noncomputable def mix {A : SSet.{u}} (q : A ⟶ A) : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ A where
  app m := ↾fun x => if vert₀ x.2.1 = 0 then q.app m x.1 else x.1
  naturality m m' θ := by
    ext ⟨x, t⟩
    change (if vert₀ ((Δ[1] : SSet.{u}).map θ t.1) = 0 then _ else _) =
      A.map θ (if _ then _ else _)
    rw [vert₀_map]
    split_ifs
    · exact NatTrans.naturality_apply q θ x
    · rfl

/-- The vertex `ε` of `∂Δ[1]`. -/
noncomputable def bdVert (ε : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm ε, by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨1 - ε, ?_⟩
    rintro ⟨k, hk⟩
    revert hk
    fin_cases ε <;> fin_cases k <;> decide⟩

/-- The inclusion `A ⟶ A ⊗ Δ[1]` at the end `ε` through `A ⊗ ∂Δ[1]`. -/
theorem ι_bdVert (ε : Fin 2) {A : SSet.{u}} :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ A ◁ ∂Δ[1].ι =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [lift_whiskerLeft, const_comp, Subfunctor.ι_app, TypeCat.ofHom_apply, lift_fst,
      lift_snd, Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply]
  rfl

/-- `mix q` at the end `0` is `q`, at the end `1` the identity. -/
theorem ι_bdVert_mix (ε : Fin 2) {A : SSet.{u}} (q : A ⟶ A) :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ mix q = if ε = 0 then q else 𝟙 A := by
  fin_cases ε <;> ext m x <;> rfl

/-- `A ⊗ ∂Δ[1] ⟶ A ⊗ Δ[1]` is a monomorphism. -/
instance {A : SSet.{u}} : Mono (A ◁ ∂Δ[1].ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  change (x, t.1) = (x', t'.1) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (Subtype.ext h₂)

/-- A homotopy from a map `Z ⊗ Δ[1] ⟶ Y` and its two ends. -/
noncomputable def homotopyMk {Z Y : SSet.{u}} {f g : Z ⟶ Y} (h : Z ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by ext m ⟨⟨x, hx⟩, _⟩; exact hx.elim

/-- Precomposition preserves the equivalence relation generated by homotopy. -/
theorem eqvGen_precomp {A B K : SSet.{u}} (f : A ⟶ B) {a b : B ⟶ K}
    (h : Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (f ≫ a) (f ≫ b) := by
  induction h with
  | rel a b r =>
    obtain ⟨H⟩ := r
    exact Relation.EqvGen.rel _ _ ⟨RelativeMorphism.Homotopy.precomp H
      (RelativeMorphism.botEquiv.symm f) (Subcomplex.isInitialBot.hom_ext _ _)⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A map of simplicial sets lifting against every monomorphism is a weak equivalence. -/
theorem isWeakEquivalence_of_rlp {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : SSet.IsWeakEquivalence p := by
  have := hp (⊥ : B.Subcomplex).ι (show Mono _ from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq.lift ≫ p = 𝟙 B := sq.fac_right
  have := hp (A ◁ ∂Δ[1].ι) (show Mono _ from inferInstance)
  have sq₂ : CommSq (mix (p ≫ sq.lift)) (A ◁ ∂Δ[1].ι) p (fst _ _ ≫ p) := ⟨by
    ext m ⟨x, t⟩
    change p.app m (if _ then _ else _) = p.app m x
    split_ifs
    · exact congrArg (fun f => f.app m (p.app m x)) hs
    · rfl⟩
  have H : SSet.Homotopy (p ≫ sq.lift) (𝟙 A) := homotopyMk sq₂.lift
    (by
      change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫ sq₂.lift = _
      rw [← ι_bdVert 0, Category.assoc, sq₂.fac_left, ι_bdVert_mix]; rfl)
    (by
      change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫ sq₂.lift = _
      rw [← ι_bdVert 1, Category.assoc, sq₂.fac_left, ι_bdVert_mix]; rfl)
  intro K _
  refine ⟨fun g => ⟨sq.lift ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · refine Relation.EqvGen.rel _ _ ⟨homotopyMk (H.h ≫ g) ?_ ?_⟩
    · rw [← Category.assoc, H.h₀, Category.assoc]
    · rw [← Category.assoc, H.h₁, Category.id_comp]
  · simpa only [← Category.assoc, hs, Category.id_comp] using eqvGen_precomp sq.lift hh

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- Flat trivial fibrations (the right lifting property against all `S`-cofibrations)
lift levelwise against every monomorphism of simplicial sets. -/
theorem rlp_monomorphisms_of_rlp_sCofibrations {X Y : SymmetricSpectrum.{u}} {p : X ⟶ Y}
    (hp : sCofibrations.{u}.rlp p) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Hom.app p n) := by
  rw [sCofibrations, MorphismProperty.rlp_llp_rlp] at hp
  refine rlp_monomorphisms_app (toSymmetricSequence.map p) (fun A B g hg => ?_) n
  exact ((Adjunction.ofIsRightAdjoint toSymmetricSequence.{u}).hasLiftingProperty_iff g p).1
    (hp _ (MorphismProperty.map_mem_map _ _ _ hg))

/-- Flat trivial fibrations are level trivial fibrations. -/
theorem rlp_sCofibrations_le_levelTrivialFibrations :
    sCofibrations.{u}.rlp ≤ levelTrivialFibrations.{u} := fun _ _ _ hp n =>
  have h := rlp_monomorphisms_of_rlp_sCofibrations hp n
  ⟨(SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h),
    isWeakEquivalence_of_rlp h⟩

/-- Every projective `G`-cofibration is a flat `G`-cofibration (flat trivial fibrations are level
trivial fibrations). -/
theorem projectiveGCofibrations_le_flatGCofibrations (G : Type*) [Group G] :
    projectiveGCofibrations.{u} G ≤ flatGCofibrations G :=
  MorphismProperty.antitone_llp fun _ _ _ hf => rlp_sCofibrations_le_levelTrivialFibrations _ hf

end SSet.SymmetricSpectrum.EquivariantSanity

namespace FinInjOmega.EquivariantSanity

/-- `σ + 1ₙ ∈ Σ_{m+n}` (the library's block sum `Equiv.Perm.blockSum`) as an endomorphism
of `m + n` in `I`. -/
def blockPerm (m n : ℕ) (σ : Equiv.Perm (Fin m)) :
    inclusions.obj (m + n) ⟶ inclusions.obj (m + n) :=
  ⟨show Fin (m + n) ↪ Fin (m + n) from (Equiv.Perm.blockSum m n (σ, 1)).toEmbedding⟩

/-- `(▷ₘ F)(k) = 0` for `k < m`: there is no injection `m + n ↪ k`. -/
theorem inducedIFunctor_obj_isZero (m : ℕ) (F : IFunctorWithAction m) (k : ℕ) (hk : k < m) :
    IsZero ((inducedIFunctor m F).obj k) := by
  have : IsEmpty (CostructuredArrow (blockSumFunctor m) (k : FinitePart)) := ⟨fun x => by
    have h1 := Fintype.card_le_of_embedding (show Fin (Nat.add m x.left.1) ↪ Fin k from x.hom.hom)
    simp only [Fintype.card_fin] at h1
    exact absurd ((Nat.le_add_right m _).trans h1) (Nat.not_le.2 hk)⟩
  refine IsZero.of_iso ?_ ((blockSumFunctor m).leftKanExtensionObjIsoColimit _ k)
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun j => isEmptyElim j

/-- The unit `x ↦ 1 ⊗ x` is `Σₘ`-balanced: `1 ⊗ σx = (σ + 1ₙ) ⊗ x`, i.e. `Σₘ` acts on `F(n)`
as `σ + 1ₙ ∈ Σ_{m+n}` acts on `(▷ₘ F)(m + n)`, through the first `m` letters. -/
theorem inducedIFunctorUnit_comm (m : ℕ) (F : IFunctorWithAction m) (n : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    (F.obj n).ρ σ ≫ inducedIFunctorUnit m F n =
      inducedIFunctorUnit m F n ≫ (inducedIFunctor m F).map (blockPerm m n σ) := by
  have hP : (blockSumFunctor m).map
      (X := (inclusions.obj n, SingleObj.star _)) (Y := (inclusions.obj n, SingleObj.star _))
      (𝟙 (inclusions.obj n), σ) =
      blockPerm m n σ := InducedCategory.hom_ext (Function.Embedding.ext fun _ => rfl)
  have h := ((blockSumFunctor m).leftKanExtensionUnit (Functor.uncurry.obj
    (F ⋙ (Action.functorCategoryEquivalence AddCommGrpCat.{0} _).functor))).naturality
      (X := (inclusions.obj n, SingleObj.star _)) (Y := (inclusions.obj n, SingleObj.star _))
      (𝟙 (inclusions.obj n), σ)
  have e : (Functor.uncurry.obj (F ⋙ (Action.functorCategoryEquivalence AddCommGrpCat.{0}
      _).functor)).map (X := (inclusions.obj n, SingleObj.star _))
      (Y := (inclusions.obj n, SingleObj.star _))
      (𝟙 (inclusions.obj n), σ) =
      (F.obj n).ρ σ := by
    simp only [Functor.uncurry_obj_map, Functor.comp_map, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
    rfl
  rw [Functor.comp_map, hP, e] at h
  exact h

end FinInjOmega.EquivariantSanity
