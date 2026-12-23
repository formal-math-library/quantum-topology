import Canon.Lemmas.DerivedGeometry.Cells.FactorizationMap
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellDifferentials

/-!
# The factorisation by cell extensions keeps injections and unions

The factorisation of `f : B ⟶ C` attaches a cell for every pair of an element of `C` and a cycle
over its differential.  So an injective map `C ⟶ C'` under `B` is injective on cells, and if `C'` is
the directed union of algebras `C i` then its cells are the union of those of the `C i`.

## Main results

* `DerivedGeometry.CellExtension.Factorization.injective_mapIndex`
* `DerivedGeometry.CellExtension.Factorization.exists_mapIndex_eq`
-/

universe w u

open CategoryTheory

namespace DerivedGeometry.CellExtension.Factorization

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B C C' : CommDGAlgCat.{u} k}

section Injective

variable {f : B ⟶ C} {f' : B ⟶ C'} {v : C ⟶ C'} (h : 𝟙 B ≫ f' = f ≫ v)

/-- The cell of the images of an element and a cycle. -/
noncomputable def mapIndex (p : (extension f).Index) : (extension f').Index :=
  ⟨p.1, cellMap (stageMap f f' (𝟙 B) v h p.1) (stageMap_q f f' (𝟙 B) v h p.1) p.2⟩

theorem map_gen_eq (p : (extension f).Index) :
    (map f f' (𝟙 B) v h).hom.toAlgHom ((extension f).gen p) = (extension f').gen (mapIndex h p) :=
  map_gen f f' (𝟙 B) v h p

variable (hv : Function.Injective v.hom.toAlgHom)
include hv

theorem injective_cellMap {m : ℕ} (hm : Function.Injective
    (stageMap f f' (𝟙 B) v h m).hom.toAlgHom) :
    Function.Injective (cellMap (stageMap f f' (𝟙 B) v h m) (stageMap_q f f' (𝟙 B) v h m)) :=
  fun _ _ e => cell_ext f (hv (congrArg (fun c => c.1.1.1) e)) (hm (congrArg (fun c => c.1.2) e))

/-- The stages of an injective map have retractions as graded algebras. -/
theorem exists_stageRetraction (m : ℕ) :
    ∃ ρ : ((tower f').stage m).R.obj.carrier →ₐ[k] ((tower f).stage m).R.obj.carrier,
      (∀ {N : ℤ} {x}, x ∈ ((tower f').stage m).R.obj.deg N →
        ρ x ∈ ((tower f).stage m).R.obj.deg N) ∧
      ∀ x, ρ ((stageMap f f' (𝟙 B) v h m).hom.toAlgHom x) = x := by
  classical
  induction m with
  | zero => exact ⟨AlgHom.id k _, fun hx => hx, fun x => rfl⟩
  | succ m ih =>
    obtain ⟨ρ, hρ, hρx⟩ := ih
    have hinj := injective_cellMap h hv (Function.LeftInverse.injective hρx)
    let y : ((tower f').cells m).Index → ((tower f).cells m).total.obj.carrier := fun p =>
      if e : ∃ q, cellMap (stageMap f f' (𝟙 B) v h m) (stageMap_q f f' (𝟙 B) v h m) q = p then
        ((tower f).cells m).gen e.choose else 0
    have hy : ∀ p, y p ∈ ((tower f).cells m).total.obj.deg (((tower f').cells m).degree p : ℤ) :=
      fun p => by
        dsimp only [y]
        split_ifs with e
        · exact ((tower f).cells m).gen_mem _
        · exact zero_mem _
    have hι : ∀ {N : ℤ} {x}, x ∈ ((tower f').stage m).R.obj.deg N →
        ((tower f).cells m).incl.hom.toAlgHom.comp ρ x ∈ ((tower f).cells m).total.obj.deg N :=
      fun hx => ((tower f).cells m).incl.hom.map_mem (hρ hx)
    let ρ' := algLift (E := (tower f').cells m)
      (((tower f).cells m).incl.hom.toAlgHom.comp ρ) hι hy
    refine ⟨ρ', fun hx => algLift_mem _ hι hy hx, fun x => DFunLike.congr_fun (algHom_ext
      (E := (tower f).cells m) (φ := ρ'.comp (stageMap f f' (𝟙 B) v h (m + 1)).hom.toAlgHom)
      (ψ := AlgHom.id k _) (fun a => ?_) fun p => ?_) x⟩
    · exact ((congrArg ρ' (stageMap_succ_incl f f' (𝟙 B) v h m a)).trans
        (algLift_incl (E := (tower f').cells m) _ hι hy _)).trans
          (congrArg ((tower f).cells m).incl.hom.toAlgHom (hρx a))
    · have e : ∃ q, cellMap (stageMap f f' (𝟙 B) v h m) (stageMap_q f f' (𝟙 B) v h m) q =
          cellMap (stageMap f f' (𝟙 B) v h m) (stageMap_q f f' (𝟙 B) v h m) p := ⟨p, rfl⟩
      exact ((congrArg ρ' (stageMap_succ_gen f f' (𝟙 B) v h m p)).trans
        (algLift_gen (E := (tower f').cells m) _ hι hy _)).trans
          ((dif_pos e).trans (congrArg _ (hinj e.choose_spec)))

theorem injective_stageMap (m : ℕ) :
    Function.Injective (stageMap f f' (𝟙 B) v h m).hom.toAlgHom :=
  have ⟨_, _, hρ⟩ := exists_stageRetraction h hv m
  Function.LeftInverse.injective hρ

/-- **An injective map of targets is injective on the cells.** -/
theorem injective_mapIndex : Function.Injective (mapIndex h) := by
  rintro ⟨m, p⟩ ⟨n, q⟩ e
  obtain rfl : m = n := congrArg Sigma.fst e
  exact congrArg _ (injective_cellMap h hv (injective_stageMap h hv m) (eq_of_heq (Sigma.mk.inj e).2))

/-- A cell comes from the smaller algebra when its element and its cycle do. -/
theorem exists_cellMap_eq {m : ℕ} (p : ((tower f').cells m).Index) {a : C.obj.carrier}
    (ha : a ∈ C.obj.deg (m : ℤ)) (hap : v.hom.toAlgHom a = p.1.1.1)
    {z : ((tower f).stage m).R.obj.carrier}
    (hz : (stageMap f f' (𝟙 B) v h m).hom.toAlgHom z = p.1.2) :
    ∃ q, cellMap (stageMap f f' (𝟙 B) v h m) (stageMap_q f f' (𝟙 B) v h m) q = p := by
  obtain ⟨ρ, hρ, hρx⟩ := exists_stageRetraction h hv m
  refine ⟨cell f ⟨a, ha⟩ z ?_ (injective_stageMap h hv m ?_) (hv ?_), cell_ext f' hap hz⟩
  · rw [← hρx z, hz]
    exact hρ p.2.1
  · rw [map_zero]
    exact ((stageMap f f' (𝟙 B) v h m).hom.map_d z).trans ((congrArg _ hz).trans p.2.2.1)
  · refine (congrArg (fun F : ((tower f).stage m).R ⟶ C' => F.hom.toAlgHom z)
      (stageMap_q f f' (𝟙 B) v h m)).symm.trans ?_
    exact ((congrArg ((tower f').stage m).state.hom.toAlgHom hz).trans p.2.2.2).trans
      ((congrArg C'.obj.d hap).symm.trans (v.hom.map_d a).symm)

end Injective

section Union

variable {ι : Type w} [Nonempty ι] {D : ι → CommDGAlgCat.{u} k} {f : ∀ i, B ⟶ D i} {f' : B ⟶ C'}
  {v : ∀ i, D i ⟶ C'} (h : ∀ i, 𝟙 B ≫ f' = f i ≫ v i)
  (hv : ∀ i, Function.Injective (v i).hom.toAlgHom)

omit [Nonempty ι] in
theorem range_stageMap_le {i j : ι} (a : D i ⟶ D j) (ha : f i ≫ a = f j) (hav : a ≫ v j = v i)
    (m : ℕ) : Set.range (stageMap (f i) f' (𝟙 B) (v i) (h i) m).hom.toAlgHom ⊆
      Set.range (stageMap (f j) f' (𝟙 B) (v j) (h j) m).hom.toAlgHom := by
  rintro _ ⟨x, rfl⟩
  have e : 𝟙 B ≫ f j = f i ≫ a := (Category.id_comp _).trans ha.symm
  have key : ∀ (u : B ⟶ B) (w : D i ⟶ C') (hw : u ≫ f' = f i ≫ w), u = 𝟙 B → w = v i →
      stageMap (f i) f' u w hw m = stageMap (f i) f' (𝟙 B) (v i) (h i) m := by
    rintro _ _ _ rfl rfl
    rfl
  refine ⟨(stageMap (f i) (f j) (𝟙 B) a e m).hom.toAlgHom x, ?_⟩
  exact congrArg (fun F : ((tower (f i)).stage m).R ⟶ ((tower f').stage m).R => F.hom.toAlgHom x)
    ((stageMap_comp (f i) (f j) (𝟙 B) a e f' (𝟙 B) (v j) (h j)
      (by rw [Category.comp_id, hav, h i]) m).symm.trans (key _ _ _ (Category.comp_id _) hav))

omit [Nonempty ι] in
include hv in
theorem range_mapIndex_le {i j : ι} (a : D i ⟶ D j) (ha : f i ≫ a = f j) (hav : a ≫ v j = v i) :
    Set.range (mapIndex (h i)) ⊆ Set.range (mapIndex (h j)) := by
  rintro _ ⟨⟨m, q⟩, rfl⟩
  obtain ⟨z, hz⟩ := range_stageMap_le h a ha hav m ⟨q.1.2, rfl⟩
  obtain ⟨p, hp⟩ := exists_cellMap_eq (h j) (hv j)
    (cellMap (stageMap (f i) f' (𝟙 B) (v i) (h i) m) (stageMap_q (f i) f' (𝟙 B) (v i) (h i) m) q)
    (a.hom.map_mem q.1.1.2) (congrArg (fun F : D i ⟶ C' => F.hom.toAlgHom q.1.1.1) hav) hz
  exact ⟨⟨m, p⟩, congrArg (Sigma.mk m) hp⟩

variable (hd : ∀ i j, ∃ l, ∃ (a : D i ⟶ D l) (b : D j ⟶ D l), f i ≫ a = f l ∧ f j ≫ b = f l ∧
    a ≫ v l = v i ∧ b ≫ v l = v j)
  (hc : ∀ (m : ℕ), ∀ c ∈ C'.obj.deg (m : ℤ), ∃ i, ∃ a ∈ (D i).obj.deg (m : ℤ),
    (v i).hom.toAlgHom a = c)
include hv hd hc

omit [Nonempty ι] in
theorem exists_cellMap_eq_of_union {m : ℕ} (hm : ∀ x : ((tower f').stage m).R.obj.carrier,
    ∃ i, x ∈ Set.range (stageMap (f i) f' (𝟙 B) (v i) (h i) m).hom.toAlgHom)
    (p : ((tower f').cells m).Index) : ∃ i q, cellMap (stageMap (f i) f' (𝟙 B) (v i) (h i) m)
      (stageMap_q (f i) f' (𝟙 B) (v i) (h i) m) q = p := by
  obtain ⟨i₁, a, ha, hap⟩ := hc m p.1.1.1 p.1.1.2
  obtain ⟨i₂, hi₂⟩ := hm p.1.2
  obtain ⟨i, a₁, a₂, ha₁, ha₂, hav₁, hav₂⟩ := hd i₁ i₂
  obtain ⟨z, hz⟩ := range_stageMap_le h a₂ ha₂ hav₂ m hi₂
  exact ⟨i, exists_cellMap_eq (h i) (hv i) p (a₁.hom.map_mem ha)
    ((congrArg (fun F : D i₁ ⟶ C' => F.hom.toAlgHom a) hav₁).trans hap) hz⟩

/-- The stages of a directed union are the unions of the stages. -/
theorem exists_stageMap_eq (m : ℕ) (x : ((tower f').stage m).R.obj.carrier) :
    ∃ i, x ∈ Set.range (stageMap (f i) f' (𝟙 B) (v i) (h i) m).hom.toAlgHom := by
  induction m with
  | zero => exact ⟨Classical.arbitrary ι, x, rfl⟩
  | succ m ih =>
    have hdir : ∀ (n i j), ∃ l,
        Set.range (stageMap (f i) f' (𝟙 B) (v i) (h i) n).hom.toAlgHom ⊆
          Set.range (stageMap (f l) f' (𝟙 B) (v l) (h l) n).hom.toAlgHom ∧
        Set.range (stageMap (f j) f' (𝟙 B) (v j) (h j) n).hom.toAlgHom ⊆
          Set.range (stageMap (f l) f' (𝟙 B) (v l) (h l) n).hom.toAlgHom := fun n i j =>
      have ⟨l, a, b, ha, hb, hav, hbv⟩ := hd i j
      ⟨l, range_stageMap_le h a ha hav n, range_stageMap_le h b hb hbv n⟩
    refine induction_generators ((tower f').cells m) (C := fun x => ∃ i, x ∈ Set.range
      (stageMap (f i) f' (𝟙 B) (v i) (h i) (m + 1)).hom.toAlgHom)
      ⟨Classical.arbitrary ι, 1, map_one _⟩ ?_ ?_ ?_ x
    · rintro _ _ ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨l, hil, hjl⟩ := hdir (m + 1) i j
      obtain ⟨x, rfl⟩ := hil hi
      obtain ⟨y, rfl⟩ := hjl hj
      exact ⟨l, x + y, map_add _ _ _⟩
    · rintro a _ ⟨j, hj⟩
      obtain ⟨i, a, rfl⟩ := ih a
      obtain ⟨l, hil, hjl⟩ := hdir (m + 1) i j
      obtain ⟨x, hx⟩ := hil ⟨_, stageMap_succ_incl (f i) f' (𝟙 B) (v i) (h i) m a⟩
      obtain ⟨y, rfl⟩ := hjl hj
      exact ⟨l, x * y, (map_mul _ _ _).trans (congrArg (· * _) hx)⟩
    · rintro p _ ⟨j, hj⟩
      obtain ⟨i, q, hq⟩ := exists_cellMap_eq_of_union h hv hd hc ih p
      obtain ⟨l, hil, hjl⟩ := hdir (m + 1) i j
      obtain ⟨x, hx⟩ := hil ⟨_, stageMap_succ_gen (f i) f' (𝟙 B) (v i) (h i) m q⟩
      obtain ⟨y, rfl⟩ := hjl hj
      exact ⟨l, x * y, (map_mul _ _ _).trans (congrArg (· * _) (hx.trans (congrArg _ hq)))⟩

/-- **The cells of a directed union are the unions of the cells.** -/
theorem exists_mapIndex_eq (p : (extension f').Index) : ∃ i, p ∈ Set.range (mapIndex (h i)) := by
  obtain ⟨m, p⟩ := p
  obtain ⟨i, q, hq⟩ := exists_cellMap_eq_of_union h hv hd hc (exists_stageMap_eq h hv hd hc m) p
  exact ⟨i, ⟨m, q⟩, congrArg (Sigma.mk m) hq⟩

end Union

end DerivedGeometry.CellExtension.Factorization
