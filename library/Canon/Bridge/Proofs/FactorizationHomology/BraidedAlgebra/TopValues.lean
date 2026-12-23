/-
Values at morphisms into one half plane, read at numbered families of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ValComparison

/-!
# Morphisms into one half plane

A morphism into one half plane that forgets nothing is a numbered family of discs, and its value is
that of the cocone there.  Read so, precomposition with renumbering, splitting and forgetting is
the renumbering, splitting and forgetting of the cocone, and isotopies act by transport.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.topDiscs`: the numbered discs of such a morphism.
* `HalfPlane.topIso`: its value is the value at these discs.

## Main results

* `HalfPlane.inertIso_top`, `pairIso_top`, `dropIso_top`: the generators.
* `HalfPlane.val_map_top`: isotopies.
* `HalfPlane.idAt_top`: the identity.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation) {s r : ℕ}

/-- A morphism into one half plane that forgets nothing. -/
abbrev IsTotal (f : Mor s 1) : Prop :=
  ∀ i, f.index i = some 0

theorem isTotal_ofConfig (c : DiscConfiguration s 1) : IsTotal (Mor.ofConfig c) :=
  fun _ => congrArg some (Subsingleton.elim _ _)

theorem isTotal_id : IsTotal (Mor.id 1) :=
  fun _ => congrArg some (Subsingleton.elim _ _)

theorem IsTotal.comp {f : Mor s r} {g : Mor r 1} (hf : ∀ i, (f.index i).isSome) (hg : IsTotal g) :
    IsTotal (f.comp g) := fun i => by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hf i)
  exact (congrArg (Option.bind · g.index) hj).trans (hg j)

/-- All sources, numbered as they are. -/
def totalNumbering {f : Mor s 1} (hf : IsTotal f) : Fin s ≃ Fibre f.index 0 where
  toFun i := ⟨i, hf i⟩
  invFun i := i.1

/-- The discs of the sources. -/
def topDiscs {f : Mor s 1} (hf : IsTotal f) : DiscEmbeddings orientation s :=
  numbered (totalNumbering hf) (f.2 0)

/-- At a configuration they are its discs. -/
theorem topDiscs_ofConfig (c : DiscConfiguration s 1) :
    topDiscs (isTotal_ofConfig c) = c.precomp whole :=
  Emb.ext' fun _ _ => rfl

/-- At the identity they are the whole disc. -/
theorem topDiscs_id : topDiscs isTotal_id = whole :=
  Emb.ext' fun _ _ => rfl

/-- The value at a morphism into one half plane, at its discs. -/
def topIso {f : Mor s 1} (hf : IsTotal f) (x : Fin s → A) :
    ((Val σ s 1).obj ⟨f⟩).obj x 0 ≅ σ.value.obj (topDiscs hf) x :=
  (atNumbering σ (totalNumbering hf) (f.2 0) fun i : Fibre f.index 0 => x i.1).symm

/-- Equal morphisms have equal readings. -/
theorem eqToHom_topIso {f f' : Mor s 1} (h : f = f') (hf : IsTotal f) (hf' : IsTotal f')
    (x : Fin s → A) :
    (eqToHom (congrArg (fun a => ((Val σ s 1).obj ⟨a⟩).obj x) h) :
        ((Val σ s 1).obj ⟨f⟩).obj x ⟶ ((Val σ s 1).obj ⟨f'⟩).obj x) 0 ≫ (topIso σ hf' x).hom =
      (topIso σ hf x).hom ≫
        (σ.value.cast (e := topDiscs hf) (e' := topDiscs hf') (by subst h; rfl) rfl).hom := by
  subst h
  simp [DiscValue.cast]

/-- The discs after a renumbering. -/
theorem topDiscs_inert (τ : Equiv.Perm (Fin r)) (h : Mor.IsInert fun i => some (τ i))
    {g : Mor r 1} (hg : IsTotal g) (hc : IsTotal ((Mor.inert (fun i => some (τ i)) h).comp g)) :
    topDiscs hc = (DiscConfiguration.relabel τ).precomp (topDiscs hg) :=
  Emb.ext' fun i z =>
    (Mor.disc_comp (Mor.inert (fun i => some (τ i)) h) g (j := τ i) rfl (hg (τ i)) (hc i) z).trans
      (congrArg (g.disc (τ i) 0 (hg (τ i))) ((toDisc.apply_symm_apply z).trans
        (Subtype.ext (show (z : ℂ) = 0 + 1 * z by ring))))

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels after a renumbering. -/
theorem eq_inertLabel_comp (τ : Equiv.Perm (Fin r)) (h : Mor.IsInert fun i => some (τ i))
    (x : Fin r → A) : x = (inertLabel (fun i => some (τ i)) h).obj x ∘ τ :=
  funext fun i => congrArg x ((h (τ i)).choose_spec.2 i rfl)

/-- Renumbering before a morphism is the renumbering of the cocone. -/
theorem inertIso_top (τ : Equiv.Perm (Fin r)) (h : Mor.IsInert fun i => some (τ i))
    {g : Mor r 1} (hg : IsTotal g) (hc : IsTotal ((Mor.inert (fun i => some (τ i)) h).comp g))
    (x : Fin r → A) :
    (((inertIso σ (fun i => some (τ i)) h).hom.app ⟨g⟩).app x 0 :
      ((Val σ r 1).obj ⟨(Mor.inert (fun i => some (τ i)) h).comp g⟩).obj x 0 ⟶
        ((Val σ r 1).obj ⟨g⟩).obj ((inertLabel (fun i => some (τ i)) h).obj x) 0) =
      (topIso σ hc x).hom ≫ (σ.move τ (topDiscs_inert τ h hg hc)
        (eq_inertLabel_comp τ h x)).hom ≫ (topIso σ hg _).inv := by
  obtain ⟨q, G⟩ := g
  rw [inertIso_hom_app]
  have key : atNumbering σ (totalNumbering hc) _ (fun i => x i.1) ≪≫
      inertCell σ (fun i => some (τ i)) h q G 0 x =
      σ.move τ (topDiscs_inert τ h hg hc) (eq_inertLabel_comp τ h x) ≪≫
        atNumbering σ (totalNumbering hg) (G 0)
          (fun i => (inertLabel (fun i => some (τ i)) h).obj x i.1) := by
    rw [← renumber_eq_move σ τ ((topDiscs_inert τ h hg hc).trans
      (relabel_precomp_eq_select τ _)) (eq_inertLabel_comp τ h x)]
    refine (renumber_trans σ _ _ _ _ _ _).trans ((renumber_congr σ ?_ _ _).trans
      (renumber_trans σ _ _ _ _ _ _).symm)
    refine Equiv.ext fun i => ?_
    exact congrArg (numbering _).symm ((congrArg (inertEquiv (fun i => some (τ i)) h q 0)
      ((numbering _).apply_symm_apply _)).trans
        (congrArg Sigma.fst (Mor.mid_eq (p := fun i => some (τ i)) (q := q) (x := 0)
          (totalNumbering hc i) (j := τ i) rfl (hg (τ i)))))
  exact (Iso.eq_inv_comp (atNumbering σ (totalNumbering hc) _ fun i => x i.1)).2
    (congrArg Iso.hom key)

/-- The discs after splitting the first. -/
theorem topDiscs_pair {g : Mor (r + 1) 1} (hg : IsTotal g) (hc : IsTotal ((pairMor r).comp g)) :
    topDiscs hc = (DiscConfiguration.pair r).precomp (topDiscs hg) :=
  Emb.ext' fun i z =>
    (Mor.disc_comp (pairMor r) g (j := (DiscConfiguration.pair r).target i) rfl (hg _) (hc i)
      z).trans
      (congrArg (g.disc _ 0 (hg _)) (toDisc.apply_symm_apply _))

/-- Splitting before a morphism is the splitting of the cocone. -/
theorem pairIso_top {g : Mor (r + 1) 1} (hg : IsTotal g) (hc : IsTotal ((pairMor r).comp g))
    (x : Fin (r + 2) → A) :
    (((pairIso σ r).hom.app ⟨g⟩).app x 0 :
      ((Val σ (r + 2) 1).obj ⟨(pairMor r).comp g⟩).obj x 0 ⟶
        ((Val σ (r + 1) 1).obj ⟨g⟩).obj ((DiscTuple.merge A r).obj x) 0) =
      (topIso σ hc x).hom ≫ (σ.value.cast (topDiscs_pair hg hc) rfl).hom ≫
        (DiscValue.fuseAt σ.fuse (topDiscs hg) x).hom ≫ (topIso σ hg _).inv := by
  obtain ⟨q, G⟩ := g
  rw [pairIso_hom_app]
  let ν : Fin r ≃ {j : Fin r // q j.succ = some (0 : Fin 1)} :=
    ⟨fun i => ⟨i, hg i.succ⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  rw [pairCell_pos σ r q 0 (hg 0) ν G x]
  refine (congrArg Iso.hom (opAt_congr σ _
    (show pairNumbering r q 0 (hg 0) ν = totalNumbering hc from Equiv.ext fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> rfl)
    (show firstNumbering r q 0 (hg 0) ν = totalNumbering hg from Equiv.ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl) _ _)).trans ?_
  simp only [opAt, Iso.trans_hom]
  refine congrArg ((topIso σ hc x).hom ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact Category.id_comp _

/-- The discs after forgetting the first. -/
theorem topDiscs_drop {g : Mor (r + 1) 1} (hg : IsTotal g) (hc : IsTotal ((dropMor r).comp g)) :
    topDiscs hc = (DiscConfiguration.drop r).precomp (topDiscs hg) :=
  Emb.ext' fun i z =>
    (Mor.disc_comp (dropMor r) g (j := (DiscConfiguration.drop r).target i) rfl (hg _) (hc i)
      z).trans
      (congrArg (g.disc _ 0 (hg _)) (toDisc.apply_symm_apply _))

/-- Forgetting before a morphism is the forgetting of the cocone. -/
theorem dropIso_top {g : Mor (r + 1) 1} (hg : IsTotal g) (hc : IsTotal ((dropMor r).comp g))
    (x : Fin r → A) :
    (((dropIso σ r).hom.app ⟨g⟩).app x 0 :
      ((Val σ r 1).obj ⟨(dropMor r).comp g⟩).obj x 0 ⟶
        ((Val σ (r + 1) 1).obj ⟨g⟩).obj ((DiscTuple.addUnit A r).obj x) 0) =
      (topIso σ hc x).hom ≫ (σ.value.cast (topDiscs_drop hg hc) rfl).hom ≫
        (DiscValue.unitAt σ.unit (topDiscs hg) x).hom ≫ (topIso σ hg _).inv := by
  obtain ⟨q, G⟩ := g
  rw [dropIso_hom_app]
  let ν : Fin r ≃ {j : Fin r // q j.succ = some (0 : Fin 1)} :=
    ⟨fun i => ⟨i, hg i.succ⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  rw [dropCell_pos σ r q 0 (hg 0) ν G x]
  refine (congrArg Iso.hom (opAt_congr σ _
    (show dropNumbering r q 0 ν = totalNumbering hc from Equiv.ext fun _ => rfl)
    (show firstNumbering r q 0 (hg 0) ν = totalNumbering hg from Equiv.ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl) _ _)).trans ?_
  simp only [opAt, Iso.trans_hom]
  refine congrArg ((topIso σ hc x).hom ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact Category.id_comp _

/-- Isotopies act by transport. -/
theorem val_map_top {f g : Mor s 1} (P : Path f g) (hf : IsTotal f) (hg : IsTotal g)
    (Q : Path (topDiscs hf) (topDiscs hg))
    (hQ : ∀ t i z h, (Q t).1 (i, z) = (P t).disc i 0 h z) (x : Fin s → A) :
    ((Val σ s 1).map (X := ⟨f⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk P)).app x 0 ≫
        (topIso σ hg x).hom =
      (topIso σ hf x).hom ≫ (σ.value.transport Q x).hom := by
  obtain ⟨p, F⟩ := f
  obtain ⟨q, G⟩ := g
  obtain rfl : p = q := Mor.index_eq_of_joined ⟨P⟩
  obtain ⟨P', rfl⟩ := Mor.exists_path P
  have hq : Q = ((P'.map (continuous_apply 0)).map (numbered (totalNumbering hf)).continuous) :=
    Path.ext (funext fun t => Emb.ext' fun i z => hQ t i z (hf i))
  have key := atNumbering_transport σ (totalNumbering hf) (P'.map (continuous_apply 0))
    (fun i : Fibre p 0 => x i.1)
  rw [Val_map_app σ P' x 0, hq]
  refine (Iso.eq_inv_comp _).2 ?_
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  exact (congrArg Iso.hom key).symm

variable (ψ : σ.oneDisc whole ≅ 𝟭 A)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The label of the whole disc. -/
theorem eq_update_zero (x : Fin 1 → A) :
    x = (DiscTuple.update (fun _ => 𝟙_ A) 0).obj (x 0) :=
  funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact (Function.update_self (0 : Fin 1) (x 0) (fun _ => 𝟙_ A)).symm

/-- At the identity the value is that at the whole disc. -/
theorem idAt_top (x : Fin 1 → A) :
    ((idAt σ ψ 1).hom.app x 0 : ((Val σ 1 1).obj ⟨Mor.id 1⟩).obj x 0 ⟶ x 0) =
      (topIso σ isTotal_id x).hom ≫ (σ.value.cast topDiscs_id (eq_update_zero x)).hom ≫
        ψ.hom.app (x 0) := by
  have h : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole) {X : Fin 1 → A}
      (hX : X = (DiscTuple.update (fun _ => 𝟙_ A) 0).obj (x 0)),
      (σ.value.cast rfl hX).hom ≫ (atWhole σ ψ e).hom.app (x 0) =
        (σ.value.cast he hX).hom ≫ ψ.hom.app (x 0) := fun he X hX => by
    subst he
    rw [atWhole_whole]
  refine (idIso_hom_app σ (atWhole σ ψ) x 0).trans ?_
  have hn : idNumbering (n := 1) 0 = totalNumbering isTotal_id :=
    Equiv.ext fun i => Subtype.ext (Subsingleton.elim _ _)
  simp only [idCell, Iso.trans_hom]
  generalize hl : idLabel_eq x 0 = hl'
  clear hl
  revert hl'
  rw [hn]
  intro hl'
  exact congrArg ((topIso σ isTotal_id x).hom ≫ ·) (h topDiscs_id hl')

end FactorizationHomology.Bridge.HalfPlane

end
