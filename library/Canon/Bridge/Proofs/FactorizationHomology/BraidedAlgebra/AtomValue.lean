/-
Values at morphisms followed by a generator.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BesideValue
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ValComparison

/-!
# Values after a generator

A morphism followed by a renumbering, the splitting or the forgetting of the first disc has in
each target a kept family, two families side by side, or none.  So its values are those of the
morphism followed by a permutation of the coordinates, the tensor product or the unit.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.PostIso`: comparisons of values after a morphism.
* `HalfPlane.inertPost`, `pairPost`, `dropPost`: those of the generators.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

section Geometry

variable {l m n : ℕ} (a : Mor m n) (q : Fin l → Option (Fin m))

/-- The discs in one target after postcomposition, at morphisms of one index. -/
def postAt (y : Fin n) :
    C(∀ j, Emb (Fibre q j), Emb (Fibre (fun i => (q i).bind a.index) y)) :=
  (Emb.select (Mor.mid q a.index y) (Mor.injective_mid _ _ y)).comp
    (Emb.substitute.comp ((ContinuousMap.const _ (a.2 y)).prodMk
      (.pi fun j : Fibre a.index y => ⟨fun G => G j.1, continuous_apply j.1⟩)))

/-- The discs after postcomposition, at morphisms of one index. -/
def postFibre : C(∀ j, Emb (Fibre q j), ∀ y, Emb (Fibre (fun i => (q i).bind a.index) y)) :=
  .pi (postAt a q)

/-- The discs after postcomposition, disc by disc. -/
theorem postAt_apply (y : Fin n) (G : ∀ j, Emb (Fibre q j))
    (i : Fibre (fun i => (q i).bind a.index) y) {j : Fin m} (hj : q i.1 = some j)
    (hy : a.index j = some y) (z : PlaneDisc) :
    (postAt a q y G).1 (i, z) = a.disc j y hy (toDisc ((G j).1 (⟨i.1, hj⟩, z))) :=
  Mor.disc_comp ⟨q, G⟩ a hj hy i.2 z

/-- A target which keeps one source whole. -/
structure KeepsAt (j₀ : Fin m) (y : Fin n) : Prop where
  index_iff : ∀ j, a.index j = some y ↔ j = j₀
  disc_eq : ∀ (h : a.index j₀ = some y) (z : PlaneDisc), a.disc j₀ y h z = toDisc.symm z

variable {a} {j₀ : Fin m} {y : Fin n} (hk : KeepsAt a j₀ y)

include hk in
/-- Reaching such a target is reaching its source. -/
theorem KeepsAt.bind_iff (o : Option (Fin m)) : o.bind a.index = some y ↔ o = some j₀ := by
  constructor
  · intro h
    obtain ⟨j, hj, hy⟩ := Option.bind_eq_some_iff.1 h
    rw [hj, (hk.index_iff j).1 hy]
  · rintro rfl
    exact (hk.index_iff j₀).2 rfl

/-- The sources of such a target are those of its source. -/
def keepEquiv : Fibre (fun i => (q i).bind a.index) y ≃ Fibre q j₀ :=
  Equiv.subtypeEquivRight fun i => hk.bind_iff (q i)

/-- Its discs are those of its source. -/
theorem postAt_keep (G : ∀ j, Emb (Fibre q j)) :
    postAt a q y G = Emb.select (keepEquiv q hk) (keepEquiv q hk).injective (G j₀) :=
  Emb.ext' fun i z =>
    ((postAt_apply a q y G i ((hk.bind_iff _).1 i.2) ((hk.index_iff j₀).2 rfl) z).trans
      (hk.disc_eq _ _)).trans (toDisc.symm_apply_apply _)

/-- A renumbering keeps every source it does not drop. -/
theorem keepsAt_inert (p : Fin m → Option (Fin n)) (h : Mor.IsInert p) (y : Fin n) :
    KeepsAt (Mor.inert p h) (source p h y) y where
  index_iff j := ⟨fun hj => (h y).choose_spec.2 j hj, fun e => e ▸ (h y).choose_spec.1⟩
  disc_eq h' z := Mor.disc_inert p h h' z

variable (r : ℕ)

/-- The splitting keeps the other sources. -/
theorem keepsAt_pair (x : Fin r) : KeepsAt (pairMor r) x.succ.succ x.succ where
  index_iff j := by
    refine ⟨fun h => ?_, fun e => by subst e; rfl⟩
    induction j using Fin.cases with
    | zero => exact absurd (Option.some_injective _ h).symm (Fin.succ_ne_zero x)
    | succ j =>
      induction j using Fin.cases with
      | zero => exact absurd (Option.some_injective _ h).symm (Fin.succ_ne_zero x)
      | succ j => exact congrArg Fin.succ (Option.some_injective _ h)
  disc_eq _ z := congrArg toDisc.symm (Subtype.ext (show ((0 : ℂ) + 1 * (z : ℂ)) = z by ring))

/-- The forgetting keeps all sources. -/
theorem keepsAt_drop (x : Fin r) : KeepsAt (dropMor r) x x.succ where
  index_iff j := ⟨fun h => Fin.succ_injective _ (Option.some_injective _ h),
    fun e => by subst e; rfl⟩
  disc_eq _ z := congrArg toDisc.symm (Subtype.ext (show ((0 : ℂ) + 1 * (z : ℂ)) = z by ring))

/-- The first target of the splitting is reached from the first two sources. -/
theorem pairMor_index_eq_zero_iff (j : Fin (r + 2)) :
    (pairMor r).index j = some 0 ↔ j = 0 ∨ j = Fin.succ 0 := by
  refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> rfl⟩
  induction j using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => exact Or.inr rfl
    | succ j => exact absurd (Option.some_injective _ h) (Fin.succ_ne_zero j)

/-- The sources in the first target of the splitting, on their sides. -/
def splitEquiv (q : Fin l → Option (Fin (r + 2))) :
    Fibre q 0 ⊕ Fibre q (Fin.succ 0) ≃ Fibre (fun i => (q i).bind (pairMor r).index) 0 :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨i.1, Option.bind_eq_some_iff.2 ⟨_, i.2, rfl⟩⟩)
      (fun i => ⟨i.1, Option.bind_eq_some_iff.2 ⟨_, i.2, rfl⟩⟩))
    ⟨fun s t h => by
      rcases s with s | s <;> rcases t with t | t <;>
        have h' := congrArg Subtype.val h
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact absurd (Option.some_injective _ (s.2.symm.trans ((congrArg q h').trans t.2)))
          (Fin.succ_ne_zero 0).symm
      · exact absurd (Option.some_injective _ (s.2.symm.trans ((congrArg q h').trans t.2)))
          (Fin.succ_ne_zero 0)
      · exact congrArg Sum.inr (Subtype.ext h'),
    fun ⟨i, hi⟩ => by
      obtain ⟨j, hj, hy⟩ := Option.bind_eq_some_iff.1 hi
      rcases (pairMor_index_eq_zero_iff r j).1 hy with rfl | rfl
      · exact ⟨Sum.inl ⟨i, hj⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, hj⟩, rfl⟩⟩

/-- The first disc of the splitting is the left half. -/
theorem disc_pairMor_zero (h : (pairMor r).index 0 = some 0) (z : PlaneDisc) :
    (pairMor r).disc 0 0 h z = halves.1 (0, z) := by
  rw [Mor.disc_ofConfig]
  rfl

/-- The second disc of the splitting is the right half. -/
theorem disc_pairMor_one (h : (pairMor r).index (Fin.succ 0) = some 0) (z : PlaneDisc) :
    (pairMor r).disc (Fin.succ 0) 0 h z = halves.1 (Fin.succ 0, z) := by
  rw [Mor.disc_ofConfig]
  rfl

/-- The discs in the first target of the splitting are side by side. -/
theorem isBeside_split (q : Fin l → Option (Fin (r + 2))) (G : ∀ j, Emb (Fibre q j)) :
    IsBeside (splitEquiv r q) (postAt (pairMor r) q 0 G) (G 0) (G (Fin.succ 0)) where
  left i z := (postAt_apply (pairMor r) q 0 G _ (j := 0) i.2 rfl z).trans (disc_pairMor_zero r _ _)
  right i z :=
    (postAt_apply (pairMor r) q 0 G _ (j := Fin.succ 0) i.2 rfl z).trans (disc_pairMor_one r _ _)

/-- Nothing reaches the forgotten target. -/
theorem isEmpty_fibre_drop (q : Fin l → Option (Fin r)) :
    IsEmpty (Fibre (fun i => (q i).bind (dropMor r).index) 0) :=
  ⟨fun ⟨i, hi⟩ => by
    obtain ⟨j, -, hy⟩ := Option.bind_eq_some_iff.1 hi
    exact Fin.succ_ne_zero j (Option.some_injective _ hy)⟩

end Geometry

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A) {l m n : ℕ}

/-- Comparisons of the values after a morphism with the values followed by a functor. -/
abbrev PostIso (h : Mor m n) (L : (Fin m → A) ⥤ (Fin n → A)) :=
  ∀ l : ℕ, FundamentalGroupoid.map (Mor.postMap (l := l) h) ⋙ Val σ l n ≅
    Val σ l m ⋙ (Functor.whiskeringRight _ _ _).obj L

/-- The values of a morphism in its targets. -/
abbrev fibreObj (q : Fin l → Option (Fin m)) (G : ∀ j, Emb (Fibre q j)) (X : Fin l → A)
    (j : Fin m) : A :=
  valueObj σ (G j) fun i => X i.1

section Constructor

variable (a : Mor m n) (L : (Fin m → A) ⥤ (Fin n → A))

/-- A comparison after a morphism from comparisons in each target. -/
def postIso
    (c : ∀ (q : Fin l → Option (Fin m)) (G : ∀ j, Emb (Fibre q j)) (y : Fin n) (X : Fin l → A),
      valueObj σ (postAt a q y G) (fun i => X i.1) ≅ L.obj (fibreObj σ q G X) y)
    (hnat : ∀ q G y {X Y : Fin l → A} (f : X ⟶ Y),
      ((value σ _).obj ⟨postAt a q y G⟩).map
          (X := fun i => X i.1) (Y := fun i => Y i.1) (fun i => f i.1) ≫ (c q G y Y).hom =
        (c q G y X).hom ≫ L.map (X := fibreObj σ q G X) (Y := fibreObj σ q G Y)
          (fun j => ((value σ _).obj ⟨G j⟩).map
            (X := fun i : Fibre q j => X i.1) (Y := fun i => Y i.1) fun i => f i.1) y)
    (htr : ∀ q {F G : ∀ j, Emb (Fibre q j)} (P : Path F G) y X,
      (valueTransport σ (P.map (postAt a q y).continuous) (fun i => X i.1)).hom ≫ (c q G y X).hom =
        (c q F y X).hom ≫ L.map (X := fibreObj σ q F X) (Y := fibreObj σ q G X)
          (fun j => (valueTransport σ (P.map (continuous_apply j))
            fun i : Fibre q j => X i.1).hom) y) :
    FundamentalGroupoid.map (Mor.postMap (l := l) a) ⋙ Val σ l n ≅
      Val σ l m ⋙ (Functor.whiskeringRight _ _ _).obj L :=
  NatIso.ofComponents
    (fun g => NatIso.ofComponents (fun X => Pi.isoMk fun y => c g.as.1 g.as.2 y X)
      fun f => funext fun y => hnat g.as.1 g.as.2 y f)
    (by
      rintro ⟨⟨q, F⟩⟩ ⟨⟨q', G⟩⟩ γ
      induction γ using Quotient.inductionOn with
      | h γ =>
        obtain rfl : q = q' := Mor.index_eq_of_joined ⟨γ⟩
        obtain ⟨P, rfl⟩ := Mor.exists_path γ
        refine NatTrans.ext (funext fun X => funext fun y => ?_)
        have hl := Val_map_app σ (P.map (postFibre a q).continuous) X y
        have hr : ((Val σ l m).map (X := ⟨⟨q, F⟩⟩) (Y := ⟨⟨q, G⟩⟩)
            (Path.Homotopic.Quotient.mk (P.map continuous_sigmaMk))).app X =
            fun j => (valueTransport σ (P.map (continuous_apply j))
              fun i : Fibre q j => X i.1).hom :=
          funext fun j => Val_map_app σ P X j
        show ((Val σ l n).map (X := ⟨⟨fun i => (q i).bind a.index, postFibre a q F⟩⟩)
            (Y := ⟨⟨fun i => (q i).bind a.index, postFibre a q G⟩⟩) (Path.Homotopic.Quotient.mk
              ((P.map (postFibre a q).continuous).map continuous_sigmaMk))).app X y ≫
              (c q G y X).hom =
          (c q F y X).hom ≫ L.map (((Val σ l m).map (X := ⟨⟨q, F⟩⟩) (Y := ⟨⟨q, G⟩⟩)
            (Path.Homotopic.Quotient.mk (P.map continuous_sigmaMk))).app X) y
        rw [hl, hr]
        exact htr q P y X)

end Constructor

section Keep

variable {a : Mor m n} {j₀ : Fin m} {y : Fin n} (hk : KeepsAt a j₀ y)
  (q : Fin l → Option (Fin m))

/-- The value in a kept target. -/
def keepCell (G : ∀ j, Emb (Fibre q j)) (X : Fin l → A) :
    valueObj σ (postAt a q y G) (fun i => X i.1) ≅ fibreObj σ q G X j₀ :=
  reindex σ (keepEquiv q hk) (postAt_keep q hk G) rfl

/-- It is natural in the labels. -/
theorem keepCell_natural (G : ∀ j, Emb (Fibre q j)) {X Y : Fin l → A} (f : X ⟶ Y) :
    ((value σ _).obj ⟨postAt a q y G⟩).map
        (X := fun i => X i.1) (Y := fun i => Y i.1) (fun i => f i.1) ≫
          (keepCell σ hk q G Y).hom =
      (keepCell σ hk q G X).hom ≫ ((value σ _).obj ⟨G j₀⟩).map
        (X := fun i : Fibre q j₀ => X i.1) (Y := fun i => Y i.1) fun i => f i.1 :=
  reindex_natural σ _ (postAt_keep q hk G)
    (X := fun i : Fibre q j₀ => X i.1) (Y := fun i => Y i.1) fun i => f i.1

/-- It commutes with transport. -/
theorem keepCell_transport {F G : ∀ j, Emb (Fibre q j)} (P : Path F G) (X : Fin l → A) :
    (valueTransport σ (P.map (postAt a q y).continuous) (fun i => X i.1)).hom ≫
        (keepCell σ hk q G X).hom =
      (keepCell σ hk q F X).hom ≫
        (valueTransport σ (P.map (continuous_apply j₀)) fun i : Fibre q j₀ => X i.1).hom :=
  congrArg Iso.hom (reindex_transport σ _ (P.map (continuous_apply j₀))
    (P.map (postAt a q y).continuous) (fun t => postAt_keep q hk (P t)) (postAt_keep q hk F)
    (postAt_keep q hk G) (X := fun i : Fibre q j₀ => X i.1) (X' := fun i => X i.1) rfl)

end Keep

/-- Renumbering after morphisms. -/
def inertPost (p : Fin m → Option (Fin n)) (h : Mor.IsInert p) :
    PostIso σ (Mor.inert p h) (inertLabel p h) := fun _ =>
  postIso σ _ _ (fun q G y X => keepCell σ (keepsAt_inert p h y) q G X)
    (fun q G y _ _ f => keepCell_natural σ (keepsAt_inert p h y) q G f)
    (fun q _ _ P y X => keepCell_transport σ (keepsAt_inert p h y) q P X)

section Empty

variable {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K] [IsEmpty K]

omit [Finite K] [IsEmpty K] in
/-- Families of no disc are equal. -/
theorem noDisc_eq (q : Fin 0 ≃ K) (e : Emb K) :
    numbered q e = (DiscConfiguration.drop 0).precomp whole :=
  Emb.ext' fun i _ => i.elim0

/-- No disc has value the unit. -/
def unitValue (e : Emb K) (X : K → A) : valueObj σ e X ≅ 𝟙_ A :=
  (atNumbering σ (Equiv.equivOfIsEmpty (Fin 0) K) e X).symm ≪≫
    σ.value.cast (noDisc_eq _ e) rfl ≪≫
    DiscValue.unitAt σ.unit whole (X ∘ Equiv.equivOfIsEmpty (Fin 0) K) ≪≫
    wholeIso σ ψ ((DiscTuple.addUnit A 0).obj (X ∘ Equiv.equivOfIsEmpty (Fin 0) K))

/-- It is natural. -/
theorem unitValue_natural (e : Emb K) {X Y : K → A} (f : X ⟶ Y) :
    ((value σ K).obj ⟨e⟩).map f ≫ (unitValue σ ψ e Y).hom = (unitValue σ ψ e X).hom := by
  let q := Equiv.equivOfIsEmpty (Fin 0) K
  have h₁ := atNumbering_natural σ q e f
  have h₂ := (unitOp σ 0).natural (noDisc_eq q e) (X := X ∘ q) (Y := Y ∘ q) rfl rfl
    (fun i => f (q i)) ((DiscTuple.addUnit A 0).map fun i => f (q i))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₃ := wholeIso_natural σ ψ ((DiscTuple.addUnit A 0).map fun i => f (q i))
  have key : ∀ {a a' b b' c c' d d' e' f' : A} (M : a ⟶ a') (αX : b ≅ a) (αY : b' ≅ a')
      (m : b ⟶ b') (cX : b ≅ c) (cY : b' ≅ c') (oX : c ≅ d) (oY : c' ≅ d') (m' : d ⟶ d')
      (wX : d ≅ e') (wY : d' ≅ f') (t : e' ⟶ f'),
      m ≫ αY.hom = αX.hom ≫ M →
      m ≫ (cY ≪≫ oY ≪≫ Iso.refl d').hom = (cX ≪≫ oX ≪≫ Iso.refl d).hom ≫ m' →
      m' ≫ wY.hom = wX.hom ≫ t →
      M ≫ (αY.symm ≪≫ cY ≪≫ oY ≪≫ wY).hom = (αX.symm ≪≫ cX ≪≫ oX ≪≫ wX).hom ≫ t := by
    intro a a' b b' c c' d d' e' f' M αX αY m cX cY oX oY m' wX wY t h₁ h₂ h₃
    simp only [Iso.trans_hom, Iso.refl_hom, Category.comp_id, Category.assoc] at h₂
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [show M = αX.inv ≫ m ≫ αY.hom by rw [h₁, Iso.inv_hom_id_assoc]]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₂, h₃]
  exact (key _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃).trans (Category.comp_id _)

/-- It commutes with bijections. -/
theorem unitValue_reindex {L : Type} [TopologicalSpace L] [DiscreteTopology L] [Finite L]
    [IsEmpty L] (v : L ≃ K) {e : Emb K} {e' : Emb L} {X : K → A} {X' : L → A}
    (he : e' = Emb.select v v.injective e) (hX : X' = X ∘ v) :
    reindex σ v he hX ≪≫ unitValue σ ψ e X = unitValue σ ψ e' X' := by
  subst he hX
  have key : ∀ (Q : Fin 0 ≃ K) (P : Fin 0 ≃ L) (_ : P.trans v = Q),
      reindex σ v (rfl : Emb.select v v.injective e = _) (rfl : X ∘ v = _) ≪≫
          ((atNumbering σ Q e X).symm ≪≫ σ.value.cast (noDisc_eq Q e) rfl ≪≫
            DiscValue.unitAt σ.unit whole (X ∘ Q) ≪≫
            wholeIso σ ψ ((DiscTuple.addUnit A 0).obj (X ∘ Q))) =
        (atNumbering σ P (Emb.select v v.injective e) (X ∘ v)).symm ≪≫
          σ.value.cast (noDisc_eq P _) rfl ≪≫
            DiscValue.unitAt σ.unit whole ((X ∘ v) ∘ P) ≪≫
            wholeIso σ ψ ((DiscTuple.addUnit A 0).obj ((X ∘ v) ∘ P)) := by
    rintro Q P rfl
    have h : atNumbering σ P _ _ ≪≫ reindex σ v rfl rfl = atNumbering σ (P.trans v) e X :=
      (atNumbering_reindex σ v P rfl rfl).trans (Iso.refl_trans _)
    have fin : ∀ {a a' b c : A} (R : a' ≅ a) (αP : b ≅ a') (αQ : b ≅ a) (rest : b ≅ c),
        αP ≪≫ R = αQ → R ≪≫ αQ.symm ≪≫ rest = αP.symm ≪≫ rest := by
      intro a a' b c R αP αQ rest hh
      subst hh
      exact Iso.ext (by simp)
    exact fin _ _ _ _ h
  exact key _ _ (Equiv.ext fun i => i.elim0)

/-- It commutes with transport. -/
theorem unitValue_transport {e e' : Emb K} (p : Path e e') (X : K → A) :
    valueTransport σ p X ≪≫ unitValue σ ψ e' X = unitValue σ ψ e X := by
  let q := Equiv.equivOfIsEmpty (Fin 0) K
  have h₁ := atNumbering_transport σ q p X
  have h₂ := (unitOp σ 0).transport (Path.refl (whole : DiscEmbeddings orientation 1))
    (p.map (numbered q).continuous) (fun t => noDisc_eq q (p t)) (noDisc_eq q e) (noDisc_eq q e')
    (X := X ∘ q) rfl
  have h₃ : σ.value.transport (Path.refl (whole : DiscEmbeddings orientation 1))
      ((DiscTuple.addUnit A 0).obj (X ∘ q)) = Iso.refl _ :=
    Iso.ext (congr_app ((σ.value 1).map_id ⟨whole⟩) _)
  have key : ∀ {a a' b b' c d f' : A} (T : a ≅ a') (αX : b ≅ a) (αY : b' ≅ a')
      (t : b ≅ b') (cX : b ≅ c) (cY : b' ≅ c) (o : c ≅ d) (R : d ≅ d) (wh : d ≅ f'),
      t ≪≫ αY = αX ≪≫ T → t ≪≫ cY ≪≫ o ≪≫ Iso.refl d = (cX ≪≫ o ≪≫ Iso.refl d) ≪≫ R →
      R = Iso.refl d →
      T ≪≫ αY.symm ≪≫ cY ≪≫ o ≪≫ wh = αX.symm ≪≫ cX ≪≫ o ≪≫ wh := by
    intro a a' b b' c d f' T αX αY t cX cY o R wh h₁ h₂ h₃
    subst h₃
    refine Iso.ext ?_
    replace h₁ := congrArg Iso.hom h₁
    replace h₂ := congrArg Iso.hom h₂
    simp only [Iso.trans_hom, Iso.refl_hom, Category.comp_id] at h₁ h₂
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [show T.hom = αX.inv ≫ t.hom ≫ αY.hom by rw [h₁, Iso.inv_hom_id_assoc]]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₂]
  exact key _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

end Empty

section Drop

variable (r : ℕ)

/-- The value in a target of the forgetting. -/
def dropPostCell (q : Fin l → Option (Fin r)) (G : ∀ j, Emb (Fibre q j)) (y : Fin (r + 1))
    (X : Fin l → A) : valueObj σ (postAt (dropMor r) q y G) (fun i => X i.1) ≅
      (DiscTuple.addUnit A r).obj (fibreObj σ q G X) y :=
  Fin.cases (motive := fun y => valueObj σ (postAt (dropMor r) q y G) (fun i => X i.1) ≅
      (DiscTuple.addUnit A r).obj (fibreObj σ q G X) y)
    (haveI := isEmpty_fibre_drop r q; unitValue σ ψ _ _)
    (fun x => keepCell σ (keepsAt_drop r x) q G X) y

/-- Forgetting after morphisms. -/
def dropPost : PostIso σ (dropMor r) (DiscTuple.addUnit A r) := fun _ =>
  postIso σ _ _ (fun q G y X => dropPostCell σ ψ r q G y X)
    (fun q G y _ _ f => by
      induction y using Fin.cases with
      | zero =>
        have := isEmpty_fibre_drop r q
        exact (unitValue_natural σ ψ _ _).trans (Category.comp_id _).symm
      | succ x => exact keepCell_natural σ (keepsAt_drop r x) q G f)
    (fun q _ _ P y X => by
      induction y using Fin.cases with
      | zero =>
        have := isEmpty_fibre_drop r q
        exact (congrArg Iso.hom (unitValue_transport σ ψ _ _)).trans (Category.comp_id _).symm
      | succ x => exact keepCell_transport σ (keepsAt_drop r x) q P X)

end Drop

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

section Pair

variable (r : ℕ)

/-- The value in a target of the splitting. -/
def pairPostCell (q : Fin l → Option (Fin (r + 2))) (G : ∀ j, Emb (Fibre q j)) (y : Fin (r + 1))
    (X : Fin l → A) : valueObj σ (postAt (pairMor r) q y G) (fun i => X i.1) ≅
      (DiscTuple.merge A r).obj (fibreObj σ q G X) y :=
  Fin.cases (motive := fun y => valueObj σ (postAt (pairMor r) q y G) (fun i => X i.1) ≅
      (DiscTuple.merge A r).obj (fibreObj σ q G X) y)
    (besideValue σ ψ (isBeside_split r q G) (X₀ := fun i => X i.1) (X₁ := fun i => X i.1)
      (fun _ => rfl) fun _ => rfl)
    (fun x => keepCell σ (keepsAt_pair r x) q G X) y

/-- Splitting after morphisms. -/
def pairPost : PostIso σ (pairMor r) (DiscTuple.merge A r) := fun _ =>
  postIso σ _ _ (fun q G y X => pairPostCell σ ψ r q G y X)
    (fun q G y X Y f => by
      induction y using Fin.cases with
      | zero =>
        exact besideValue_natural σ ψ (isBeside_split r q G) (X := fun i => X i.1)
          (Z := fun i => Y i.1) (X₀ := fun i => X i.1) (Z₀ := fun i => Y i.1)
          (X₁ := fun i => X i.1) (Z₁ := fun i => Y i.1) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun i => f i.1) (fun i => f i.1) (fun i => f i.1)
          (fun i => (Category.comp_id _).trans (Category.id_comp _).symm)
          (fun i => (Category.comp_id _).trans (Category.id_comp _).symm)
      | succ x => exact keepCell_natural σ (keepsAt_pair r x) q G f)
    (fun q _ _ P y X => by
      induction y using Fin.cases with
      | zero =>
        exact congrArg Iso.hom (besideValue_transport σ ψ _ (P.map (continuous_apply 0))
          (P.map (continuous_apply (Fin.succ 0))) (fun t => isBeside_split r q (P t))
          (isBeside_split r q _) (isBeside_split r q _) (X := fun i => X i.1)
          (X₀ := fun i => X i.1) (X₁ := fun i => X i.1) (fun _ => rfl) (fun _ => rfl))
      | succ x => exact keepCell_transport σ (keepsAt_pair r x) q P X)

end Pair

end FactorizationHomology.Bridge.HalfPlane

end
